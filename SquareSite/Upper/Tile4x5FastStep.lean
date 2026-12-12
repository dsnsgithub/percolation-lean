import SquareSite.Upper.Tile4x5Master
import SquareSite.Upper.Tile4x5.MasterEdges
import SquareSite.Upper.Tile4x5.Geom

/-!
# Fast Degree-D & Master-Edge 4×5 Step Verification Engine (`Tile4x5FastStep.lean`)

Provides three high-speed, 100% kernel-checked verification engines that sit cleanly
on top of the already-built `Tile4x5Master`, `Geom`, and `MasterEdges` modules:

1. **Degree-`D` Bernstein Enclosure via Kronecker `B = 928`**: compresses the degree-52
   basis polynomials (`tpLo`, `tpHi`, `tsLo`, `tsHi`) down to degree `D ∈ [6, 14]`
   with purely non-negative lower/upper bounds `(L, U)` and power-of-2 scaling `2^{qShift[j]}`.
2. **Direct Master-Edge Flow Balance**: verifies scaled flow balance directly against
   the pre-verified `masterRawAll` edges (0s `hedges`) using 2-level `BTree 8` buckets
   and 64-bit-lane SWAR inequalities.
3. **Fused Multi-Step `hhist` Pass**: scans `AllRuns` ONCE across all 10 steps (94 modes
   total, packed at `L = 96` bits/lane) using a 3-level `Vec21 / Vec13 / Vec13` feature-weight
   trie and chunked leaf ranges over `leafRunsFast`.
-/

namespace SquareSite.Upper.Tile4x5FastStep

open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TileMaster
open SquareSite.Upper.TileCertBridge
open SquareSite.Upper.Tile4x5Engine
open SquareSite.Upper.Tile4x5Flow
open SquareSite.Upper.TilePartition
open SquareSite.Upper.Tile4x5Basis
open SquareSite.Upper.Tile4x5Geom
open SquareSite.Upper.Tile4x5Canon
open SquareSite.Upper.Tile4x5Witness
open SquareSite.Upper.Tile4x5Master
open SquareSite.Upper.Tile4x5

/-! ### Part 1: Fast 3-Level Feature Trie (`Vec13`, `Vec21`, `FEntry`) & SWAR Inequalities -/

inductive Vec13 (α : Type) where
  | mk (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : α)

def Vec13.get {α : Type} (v : Vec13 α) (i : ℕ) : α :=
  match v with
  | .mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 =>
    match i with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
    | 5 => v5 | 6 => v6 | 7 => v7 | 8 => v8 | 9 => v9
    | 10 => v10 | 11 => v11 | _ => v12

inductive Vec21 (α : Type) where
  | mk (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 : α)

def Vec21.get {α : Type} (v : Vec21 α) (i : ℕ) : α :=
  match v with
  | .mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 =>
    match i with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
    | 5 => v5 | 6 => v6 | 7 => v7 | 8 => v8 | 9 => v9
    | 10 => v10 | 11 => v11 | 12 => v12 | 13 => v13 | 14 => v14
    | 15 => v15 | 16 => v16 | 17 => v17 | 18 => v18 | 19 => v19
    | _ => v20

/-- 15 packed multi-mode feature weights at a single `(n1, at_, dt)` key:
5 positive features (`f0`, `f11..f14`) and 10 negative features (`f1..f10`). -/
structure FEntry where
  p0 : ℕ
  p11 : ℕ
  p12 : ℕ
  p13 : ℕ
  p14 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  n6 : ℕ
  n7 : ℕ
  n8 : ℕ
  n9 : ℕ
  n10 : ℕ

/-- Bitmask with bit `L - 1` set in each of the `n` lanes of width `L`. -/
def swarMask (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (1 <<< (L - 1)) ||| (swarMask L n <<< L)

/-- SWAR simultaneous `≤` across `n` lanes of width `L` (each lane `< 2^(L-1)`). -/
def swarLe (L n a b : ℕ) : Bool :=
  let M := swarMask L n
  (((b + M) - a) &&& M) == M

private theorem swarMask_eq_add {L : ℕ} (hL : 0 < L) (n : ℕ) :
    swarMask L (n + 1) = 2 ^ (L - 1) + 2 ^ L * swarMask L n := by
  change ((1 <<< (L - 1)) ||| (swarMask L n <<< L)) = 2 ^ (L - 1) + 2 ^ L * swarMask L n
  have h1 : (1 <<< (L - 1)) = 2 ^ (L - 1) := by simp [Nat.shiftLeft_eq]
  have h2 : (swarMask L n <<< L) = 2 ^ L * swarMask L n := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [h1, h2]
  have hlt : 2 ^ (L - 1) < 2 ^ L := Nat.pow_lt_pow_right (by omega) (by omega)
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or]
  have hadd : (2 ^ (L - 1) + 2 ^ L * swarMask L n).testBit k =
      ((2 ^ (L - 1)).testBit k || (2 ^ L * swarMask L n).testBit k) := by
    by_cases hk : k < L
    · have hmul : (2 ^ L * swarMask L n).testBit k = false := by
        rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        have : ¬ (L ≤ k) := by omega
        simp [this]
      rw [hmul, Bool.or_false]
      have hmod : (2 ^ (L - 1) + 2 ^ L * swarMask L n) % 2 ^ L = 2 ^ (L - 1) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have htb := congrArg (fun z => z.testBit k) hmod
      rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and] at htb
      exact htb
    · have hlo : (2 ^ (L - 1)).testBit k = false := by
        rw [Nat.testBit_two_pow]; simp [show L - 1 ≠ k by omega]
      rw [hlo, Bool.false_or]
      have hdiv : (2 ^ (L - 1) + 2 ^ L * swarMask L n) / 2 ^ L = swarMask L n := by
        rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos L), Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hmul : (2 ^ L * swarMask L n) / 2 ^ L = swarMask L n := by
        rw [Nat.mul_div_right _ (Nat.two_pow_pos L)]
      have hsub : k = L + (k - L) := by omega
      rw [hsub, Nat.add_comm L (k - L), ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow, hdiv, hmul]
  simpa using hadd.symm

private theorem lane_div_two_pow (L m x : ℕ) :
    lane L m (x / 2 ^ L) = lane L (m + 1) x := by
  simp only [lane, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem lane_zero (L x : ℕ) : lane L 0 x = x % 2 ^ L := by
  simp [lane, Nat.shiftLeft_eq]

private theorem le_add_swarMask {L : ℕ} (hL : 0 < L) :
    ∀ n a b, a < 2 ^ (L * n) → (∀ j < n, lane L j a < 2 ^ (L - 1)) →
      a ≤ b + swarMask L n := by
  intro n; induction n with
  | zero => intro a b ha _; simp at ha; omega
  | succ n ih =>
    intro a b ha hlane
    have hdiv_a : a / 2 ^ L < 2 ^ (L * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)]
      calc a < 2 ^ (L * (n + 1)) := ha
        _ = 2 ^ (L * n) * 2 ^ L := by rw [Nat.mul_succ, Nat.pow_add]
    have hih := ih (a / 2 ^ L) (b / 2 ^ L) hdiv_a (fun j hj => by
      rw [lane_div_two_pow]; exact hlane (j + 1) (Nat.succ_lt_succ hj))
    have ha0 : a % 2 ^ L < 2 ^ (L - 1) := by
      have := hlane 0 (Nat.succ_pos n); rwa [lane_zero] at this
    have hM := swarMask_eq_add hL n
    have ha_eq := Nat.div_add_mod a (2 ^ L)
    have hb_eq := Nat.div_add_mod b (2 ^ L)
    have hmul : 2 ^ L * (a / 2 ^ L) ≤ 2 ^ L * (b / 2 ^ L + swarMask L n) :=
      Nat.mul_le_mul_left _ hih
    rw [Nat.mul_add] at hmul
    rw [hM]
    omega

/-- Soundness of `swarLe`: if every lane of `a` and `b` is `< 2^(L-1)`, then `swarLe L n a b = true`
implies `lane L j a ≤ lane L j b` for all `j < n`. -/
theorem lane_le_of_swarLe {L : ℕ} (hL : 0 < L) {n a b : ℕ}
    (ha : a < 2 ^ (L * n)) (hb : b < 2 ^ (L * n))
    (hla : ∀ j < n, lane L j a < 2 ^ (L - 1))
    (hlb : ∀ j < n, lane L j b < 2 ^ (L - 1))
    (hchk : swarLe L n a b = true) :
    ∀ j < n, lane L j a ≤ lane L j b := by
  unfold swarLe at hchk
  simp only [beq_iff_eq] at hchk
  induction n generalizing a b with
  | zero => intro j hj; omega
  | succ n ih =>
    have ha0 : a % 2 ^ L < 2 ^ (L - 1) := by
      have := hla 0 (Nat.succ_pos n); rwa [lane_zero] at this
    have hb0 : b % 2 ^ L < 2 ^ (L - 1) := by
      have := hlb 0 (Nat.succ_pos n); rwa [lane_zero] at this
    have hdiv_a : a / 2 ^ L < 2 ^ (L * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)]
      calc a < 2 ^ (L * (n + 1)) := ha
        _ = 2 ^ (L * n) * 2 ^ L := by rw [Nat.mul_succ, Nat.pow_add]
    have hdiv_b : b / 2 ^ L < 2 ^ (L * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)]
      calc b < 2 ^ (L * (n + 1)) := hb
        _ = 2 ^ (L * n) * 2 ^ L := by rw [Nat.mul_succ, Nat.pow_add]
    have hla' : ∀ j < n, lane L j (a / 2 ^ L) < 2 ^ (L - 1) := fun j hj => by
      rw [lane_div_two_pow]; exact hla (j + 1) (Nat.succ_lt_succ hj)
    have hlb' : ∀ j < n, lane L j (b / 2 ^ L) < 2 ^ (L - 1) := fun j hj => by
      rw [lane_div_two_pow]; exact hlb (j + 1) (Nat.succ_lt_succ hj)
    have hhi_le : a / 2 ^ L ≤ b / 2 ^ L + swarMask L n :=
      le_add_swarMask hL n (a / 2 ^ L) (b / 2 ^ L) hdiv_a hla'
    have hpowL : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
      have h1 : L = (L - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_two]
    have hd0_lt : b % 2 ^ L + 2 ^ (L - 1) - a % 2 ^ L < 2 ^ L := by omega
    have hdiff_eq : b + swarMask L (n + 1) - a =
        (b % 2 ^ L + 2 ^ (L - 1) - a % 2 ^ L) +
        2 ^ L * (b / 2 ^ L + swarMask L n - a / 2 ^ L) := by
      rw [swarMask_eq_add hL n]
      have ha_eq := Nat.div_add_mod a (2 ^ L)
      have hb_eq := Nat.div_add_mod b (2 ^ L)
      have hmul_sub : 2 ^ L * (b / 2 ^ L + swarMask L n - a / 2 ^ L) =
          2 ^ L * (b / 2 ^ L + swarMask L n) - 2 ^ L * (a / 2 ^ L) :=
        Nat.mul_sub_left_distrib _ _ _
      have hmul_le : 2 ^ L * (a / 2 ^ L) ≤ 2 ^ L * (b / 2 ^ L + swarMask L n) :=
        Nat.mul_le_mul_left _ hhi_le
      rw [Nat.mul_add] at hmul_le hmul_sub
      omega
    -- Check bit `L - 1` of `hchk` to deduce `a % 2^L ≤ b % 2^L`
    have hbit0 : ((b + swarMask L (n + 1) - a) &&& swarMask L (n + 1)).testBit (L - 1) =
        (swarMask L (n + 1)).testBit (L - 1) := congrArg (fun z => z.testBit (L - 1)) hchk
    have hM_bit0 : (swarMask L (n + 1)).testBit (L - 1) = true := by
      have hmodM : swarMask L (n + 1) % 2 ^ L = 2 ^ (L - 1) := by
        rw [swarMask_eq_add hL n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have := congrArg (fun z => z.testBit (L - 1)) hmodM
      simpa [Nat.testBit_mod_two_pow, show L - 1 < L by omega, Nat.testBit_two_pow] using this
    rw [Nat.testBit_and, hM_bit0, Bool.and_true] at hbit0
    have hd0_mod : (b + swarMask L (n + 1) - a) % 2 ^ L = b % 2 ^ L + 2 ^ (L - 1) - a % 2 ^ L := by
      rw [hdiff_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0_lt]
    have hbit_d0 : (b % 2 ^ L + 2 ^ (L - 1) - a % 2 ^ L).testBit (L - 1) = true := by
      have := congrArg (fun z => z.testBit (L - 1)) hd0_mod
      simpa [Nat.testBit_mod_two_pow, show L - 1 < L by omega, hbit0] using this.symm
    have hge_pow : 2 ^ (L - 1) ≤ b % 2 ^ L + 2 ^ (L - 1) - a % 2 ^ L := by
      by_contra hlt
      push_neg at hlt
      have : (b % 2 ^ L + 2 ^ (L - 1) - a % 2 ^ L).testBit (L - 1) = false :=
        Nat.testBit_lt_two_pow hlt
      rw [this] at hbit_d0; cases hbit_d0
    have hle0 : a % 2 ^ L ≤ b % 2 ^ L := by omega
    -- Check higher bits (`div 2^L`) of `hchk` to apply IH
    have hhi_chk : ((b / 2 ^ L + swarMask L n - a / 2 ^ L) &&& swarMask L n) = swarMask L n := by
      apply Nat.eq_of_testBit_eq; intro k
      have htb := congrArg (fun z => z.testBit (L + k)) hchk
      rw [Nat.testBit_and] at htb ⊢
      have hdiv_diff : (b + swarMask L (n + 1) - a) / 2 ^ L =
          b / 2 ^ L + swarMask L n - a / 2 ^ L := by
        rw [hdiff_eq, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos L),
            Nat.div_eq_of_lt hd0_lt, Nat.add_zero]
      have hdiv_M : swarMask L (n + 1) / 2 ^ L = swarMask L n := by
        rw [swarMask_eq_add hL n, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos L),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [Nat.add_comm L k, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow,
          hdiv_diff, hdiv_M] at htb
      exact htb
    have hhi := ih hdiv_a hdiv_b hla' hlb' hhi_chk
    intro j hj
    cases j with
    | zero => rwa [lane_zero, lane_zero]
    | succ j =>
      rw [← lane_div_two_pow, ← lane_div_two_pow]
      exact hhi j (Nat.lt_of_succ_lt_succ hj)

/-- Scalar multiplication of a packed `Nat` preserves every lane without carry. -/
theorem lane_mul_scalar {B L c x : ℕ}
    (hx : x < 2 ^ (B * L))
    (hno : ∀ m < L, c * lane B m x < 2 ^ B) :
    (c * x < 2 ^ (B * L)) ∧ (∀ m < L, lane B m (c * x) = c * lane B m x) := by
  induction c with
  | zero =>
    refine ⟨by simpa using Nat.two_pow_pos (B * L), fun m _ => by simp [lane]⟩
  | succ c ih =>
    have hno_c : ∀ m < L, c * lane B m x < 2 ^ B := fun m hm => by
      have := hno m hm
      have : c * lane B m x ≤ (c + 1) * lane B m x := Nat.mul_le_mul_right _ (Nat.le_succ c)
      omega
    obtain ⟨hcx_lt, hcx_lane⟩ := ih hno_c
    have hadd_no : ∀ m < L, lane B m (c * x) + lane B m x < 2 ^ B := fun m hm => by
      rw [hcx_lane m hm]
      have := hno m hm
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    obtain ⟨hsum_lt, hsum_lane⟩ := lane_add_no_carry hcx_lt hx hadd_no
    rw [Nat.add_mul, Nat.one_mul]
    refine ⟨hsum_lt, fun m hm => ?_⟩
    rw [hsum_lane m hm, hcx_lane m hm, Nat.add_mul, Nat.one_mul]

/-! ### Part 2: Kronecker `B = 928` Degree-`D` Basis Enclosure -/

/-- Natural-number polynomial multiplication. -/
def polyAddNat : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddNat xs ys

def polyMulNat : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | _ => polyAddNat (bs.map (a * ·)) (0 :: polyMulNat as bs)

def polyElevNat (p : List ℕ) : List ℕ :=
  polyAddNat p (0 :: p)

def polyElevNatN : ℕ → List ℕ → List ℕ
  | 0, p => p
  | k + 1, p => polyElevNatN k (polyElevNat p)

/-- Kronecker packing of a `List ℕ` at bit-width `B` per coefficient. -/
def kPack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + (kPack B as <<< B)

theorem kPack_lt {B : ℕ} (P : List ℕ) (h : ∀ a ∈ P, a < 2 ^ B) :
    kPack B P < 2 ^ (B * P.length) := by
  induction P with
  | nil => simp [kPack]
  | cons a as ih =>
    simp only [kPack, List.length_cons, Nat.shiftLeft_eq]
    have ha : a < 2 ^ B := h a List.mem_cons_self
    have has : kPack B as < 2 ^ (B * as.length) := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hpow : 2 ^ (B * (as.length + 1)) = 2 ^ (B * as.length) * 2 ^ B := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [hpow]
    have hmul : kPack B as * 2 ^ B + 2 ^ B ≤ 2 ^ (B * as.length) * 2 ^ B := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ has
    omega

theorem lane_kPack {B : ℕ} (P : List ℕ) (h : ∀ a ∈ P, a < 2 ^ B) (m : ℕ) :
    lane B m (kPack B P) = P.getD m 0 := by
  induction P generalizing m with
  | nil => simp [kPack, lane]
  | cons a as ih =>
    have ha : a < 2 ^ B := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [kPack, Nat.shiftLeft_eq]
    cases m with
    | zero =>
      rw [lane_zero, Nat.mul_comm (kPack B as), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rfl
    | succ m =>
      rw [← lane_div_two_pow, Nat.mul_comm (kPack B as), Nat.add_comm,
          Nat.mul_add_div (Nat.two_pow_pos B), Nat.div_eq_of_lt ha, Nat.add_zero, has m]
      rfl

theorem kPack_polyAddNat {B : ℕ} (P Q : List ℕ) :
    kPack B (polyAddNat P Q) = kPack B P + kPack B Q := by
  induction P generalizing Q with
  | nil => simp [polyAddNat, kPack]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyAddNat, kPack]
    | cons b bs =>
      simp only [polyAddNat, kPack, Nat.shiftLeft_eq, ih bs]
      ring

theorem kPack_map_mul {B : ℕ} (c : ℕ) (P : List ℕ) :
    kPack B (P.map (c * ·)) = c * kPack B P := by
  induction P with
  | nil => simp [kPack]
  | cons a as ih =>
    simp only [List.map_cons, kPack, Nat.shiftLeft_eq, ih]
    ring

theorem kPack_polyMulNat {B : ℕ} (P Q : List ℕ) :
    kPack B (polyMulNat P Q) = kPack B P * kPack B Q := by
  induction P with
  | nil => simp [polyMulNat, kPack]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyMulNat, kPack]
    | cons b bs =>
      simp only [polyMulNat, kPack_polyAddNat, kPack_map_mul, kPack, Nat.shiftLeft_eq, ih]
      ring

theorem kPack_polyElevNat {B : ℕ} (P : List ℕ) :
    kPack B (polyElevNat P) = (1 + (1 <<< B)) * kPack B P := by
  unfold polyElevNat
  rw [kPack_polyAddNat]
  simp only [kPack, Nat.shiftLeft_eq]
  ring

theorem kPack_polyElevNatN {B : ℕ} (k : ℕ) (P : List ℕ) :
    kPack B (polyElevNatN k P) = (1 + (1 <<< B)) ^ k * kPack B P := by
  induction k generalizing P with
  | zero => simp [polyElevNatN]
  | succ k ih =>
    rw [polyElevNatN, ih, kPack_polyElevNat]
    ring

theorem polyAddNat_map_ofNat (P Q : List ℕ) :
    (polyAddNat P Q).map Int.ofNat = polyAdd (P.map Int.ofNat) (Q.map Int.ofNat) := by
  induction P generalizing Q with
  | nil => simp [polyAddNat, polyAdd]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyAddNat, polyAdd]
    | cons b bs => simp [polyAddNat, polyAdd, ih bs]

theorem polyMulNat_map_ofNat (P Q : List ℕ) :
    (polyMulNat P Q).map Int.ofNat = polyMul (P.map Int.ofNat) (Q.map Int.ofNat) := by
  induction P with
  | nil => simp [polyMulNat, polyMul]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyMulNat, polyMul]
    | cons b bs =>
      simp only [polyMulNat, polyMul, polyAddNat_map_ofNat, List.map_cons, ih]
      congr 1
      unfold polyScale
      simp only [List.map_cons, List.map_map, Function.comp_def, Int.ofNat_eq_natCast, Nat.cast_mul]

theorem polyElevNat_map_ofNat (P : List ℕ) :
    (polyElevNat P).map Int.ofNat = polyElev (P.map Int.ofNat) := by
  unfold polyElevNat polyElev
  rw [polyAddNat_map_ofNat]; rfl

theorem polyElevNatN_map_ofNat (k : ℕ) (P : List ℕ) :
    (polyElevNatN k P).map Int.ofNat = polyElevN k (P.map Int.ofNat) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih => rw [polyElevNatN, polyElevN, ih, polyElevNat_map_ofNat]

theorem polyScaleNat_map_ofNat (c : ℕ) (P : List ℕ) :
    (P.map (c * ·)).map Int.ofNat = polyScale (Int.ofNat c) (P.map Int.ofNat) := by
  unfold polyScale
  simp only [List.map_map, Function.comp_def, Int.ofNat_eq_natCast, Nat.cast_mul]

/-- Natural-number versions of `pPoly`, `qPoly`, `sPoly`, `rPoly`, `tpLoPoly`, `tpHiPoly`,
`tsLoPoly`, `tsHiPoly` for standard-grid steps with `pLo ≤ 1`. -/
def pPolyNat (st : QuadStep4x5) : List ℕ :=
  [4 * st.pHiNum + st.cLo + st.cHi, 8 * st.pHiNum + 2 * st.cHi, 4 * st.pHiNum]

def qPolyNat (st : QuadStep4x5) : List ℕ :=
  [pDenom4x5 - (4 * st.pHiNum + st.cLo + st.cHi),
   2 * pDenom4x5 - (8 * st.pHiNum + 2 * st.cHi),
   pDenom4x5 - 4 * st.pHiNum]

def sPolyNat (st : QuadStep4x5) : List ℕ :=
  [st.sLoNum / 500000000, st.sHiNum / 500000000]

def rPolyNat (st : QuadStep4x5) : List ℕ :=
  [sDenom4x5 - st.sLoNum / 500000000, sDenom4x5 - st.sHiNum / 500000000]

def polyPowNat (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => polyMulNat p (polyPowNat p n)

theorem polyPowNat_map_ofNat (p : List ℕ) (n : ℕ) :
    (polyPowNat p n).map Int.ofNat = polyPow (p.map Int.ofNat) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [polyPowNat, polyPow, polyMulNat_map_ofNat, ih]

theorem kPack_polyPowNat {B : ℕ} (p : List ℕ) (n : ℕ) :
    kPack B (polyPowNat p n) = (kPack B p) ^ n := by
  induction n with
  | zero => simp [polyPowNat, kPack]
  | succ n ih => rw [polyPowNat, kPack_polyMulNat, ih, pow_succ']

def tpLoPolyNat (st : QuadStep4x5) (n1 at_ dt : ℕ) : List ℕ :=
  (polyElevNatN (13 - at_)
    (polyMulNat
      (polyMulNat (polyPowNat (pPolyNat st) n1) (polyPowNat (qPolyNat st) (19 - n1)))
      (polyMulNat (polyMulNat (polyPowNat (sPolyNat st) dt) (polyPowNat (rPolyNat st) (at_ - dt))) [1, 0]))).map
    ((pDenom4x5 * sDenom4x5 ^ (12 - at_)) * ·)

def tpHiPolyNat (st : QuadStep4x5) (n1 at_ dt : ℕ) : List ℕ :=
  (polyElevNatN (13 - at_)
    (polyMulNat
      (polyMulNat (polyPowNat (pPolyNat st) n1) (polyPowNat (qPolyNat st) (19 - n1)))
      (polyMulNat (polyMulNat (polyPowNat (sPolyNat st) dt) (polyPowNat (rPolyNat st) (at_ - dt))) [0, 1]))).map
    ((pDenom4x5 * sDenom4x5 ^ (12 - at_)) * ·)

def tsLoPolyNat (st : QuadStep4x5) (n1 at_ dt : ℕ) : List ℕ :=
  (polyElevNatN (12 - at_)
    (polyMulNat
      (polyMulNat (polyPowNat (pPolyNat st) n1) (polyPowNat (qPolyNat st) (20 - n1)))
      (polyMulNat (polyMulNat (polyPowNat (sPolyNat st) dt) (polyPowNat (rPolyNat st) (at_ - 1 - dt))) [1, 0]))).map
    ((sDenom4x5 ^ (13 - at_)) * ·)

def tsHiPolyNat (st : QuadStep4x5) (n1 at_ dt : ℕ) : List ℕ :=
  (polyElevNatN (12 - at_)
    (polyMulNat
      (polyMulNat (polyPowNat (pPolyNat st) n1) (polyPowNat (qPolyNat st) (20 - n1)))
      (polyMulNat (polyMulNat (polyPowNat (sPolyNat st) dt) (polyPowNat (rPolyNat st) (at_ - 1 - dt))) [0, 1]))).map
    ((sDenom4x5 ^ (13 - at_)) * ·)

theorem pPolyNat_map (st : QuadStep4x5) : (pPolyNat st).map Int.ofNat = pPoly st := rfl

theorem qPolyNat_map {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) :
    (qPolyNat st).map Int.ofNat = qPoly st := by
  have hD : pDenom4x5 = 4 * st.denom := by rw [hstd.1]; rfl
  have h1 : 4 * st.pHiNum + st.cLo + st.cHi ≤ pDenom4x5 := by omega
  have h2 : 8 * st.pHiNum + 2 * st.cHi ≤ 2 * pDenom4x5 := by omega
  have h3 : 4 * st.pHiNum ≤ pDenom4x5 := by omega
  simp only [qPolyNat, qPoly, List.map_cons, List.map_nil]
  congr 1
  · exact Int.ofNat_sub h1
  · congr 1
    · exact Int.ofNat_sub h2
    · congr 1; exact Int.ofNat_sub h3

theorem sPolyNat_map (st : QuadStep4x5) : (sPolyNat st).map Int.ofNat = sPoly st := rfl

theorem rPolyNat_map {st : QuadStep4x5} (hstd : IsStdGrid st) :
    (rPolyNat st).map Int.ofNat = rPoly st := by
  rcases hstd with ⟨_, _, _, hHi, hHiLe⟩
  have h1 : st.sLoNum / 500000000 ≤ sDenom4x5 := by unfold sDenom4x5; omega
  have h2 : st.sHiNum / 500000000 ≤ sDenom4x5 := by unfold sDenom4x5; omega
  simp only [rPolyNat, rPoly, List.map_cons, List.map_nil]
  congr 1
  · exact Int.ofNat_sub h1
  · congr 1; exact Int.ofNat_sub h2

theorem tpLoPolyNat_map {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) (n1 at_ dt : ℕ) :
    (tpLoPolyNat st n1 at_ dt).map Int.ofNat = tpLoPoly st n1 at_ dt := by
  unfold tpLoPolyNat tpLoPoly
  rw [polyScaleNat_map_ofNat, polyElevNatN_map_ofNat, polyMulNat_map_ofNat,
      polyMulNat_map_ofNat, polyMulNat_map_ofNat, polyMulNat_map_ofNat,
      polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat,
      pPolyNat_map, qPolyNat_map hstd hpLo_eq hpLo_le, sPolyNat_map, rPolyNat_map hstd]
  rfl

theorem tpHiPolyNat_map {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) (n1 at_ dt : ℕ) :
    (tpHiPolyNat st n1 at_ dt).map Int.ofNat = tpHiPoly st n1 at_ dt := by
  unfold tpHiPolyNat tpHiPoly
  rw [polyScaleNat_map_ofNat, polyElevNatN_map_ofNat, polyMulNat_map_ofNat,
      polyMulNat_map_ofNat, polyMulNat_map_ofNat, polyMulNat_map_ofNat,
      polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat,
      pPolyNat_map, qPolyNat_map hstd hpLo_eq hpLo_le, sPolyNat_map, rPolyNat_map hstd]
  rfl

theorem tsLoPolyNat_map {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) (n1 at_ dt : ℕ) :
    (tsLoPolyNat st n1 at_ dt).map Int.ofNat = tsLoPoly st n1 at_ dt := by
  unfold tsLoPolyNat tsLoPoly
  rw [polyScaleNat_map_ofNat, polyElevNatN_map_ofNat, polyMulNat_map_ofNat,
      polyMulNat_map_ofNat, polyMulNat_map_ofNat, polyMulNat_map_ofNat,
      polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat,
      pPolyNat_map, qPolyNat_map hstd hpLo_eq hpLo_le, sPolyNat_map, rPolyNat_map hstd]
  rfl

theorem tsHiPolyNat_map {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) (n1 at_ dt : ℕ) :
    (tsHiPolyNat st n1 at_ dt).map Int.ofNat = tsHiPoly st n1 at_ dt := by
  unfold tsHiPolyNat tsHiPoly
  rw [polyScaleNat_map_ofNat, polyElevNatN_map_ofNat, polyMulNat_map_ofNat,
      polyMulNat_map_ofNat, polyMulNat_map_ofNat, polyMulNat_map_ofNat,
      polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat, polyPowNat_map_ofNat,
      pPolyNat_map, qPolyNat_map hstd hpLo_eq hpLo_le, sPolyNat_map, rPolyNat_map hstd]
  rfl

/-- Sum of coefficients of a `List ℕ` polynomial (used for exact Kronecker no-carry bounds). -/
def sumCoeffs (P : List ℕ) : ℕ := P.sum

theorem mem_le_sumCoeffs {P : List ℕ} {a : ℕ} (ha : a ∈ P) : a ≤ sumCoeffs P := by
  unfold sumCoeffs; exact List.le_sum_of_mem ha

theorem sumCoeffs_polyAddNat (P Q : List ℕ) :
    sumCoeffs (polyAddNat P Q) = sumCoeffs P + sumCoeffs Q := by
  induction P generalizing Q with
  | nil => simp [polyAddNat, sumCoeffs]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyAddNat, sumCoeffs]
    | cons b bs =>
      have hstep : polyAddNat (a :: as) (b :: bs) = (a + b) :: polyAddNat as bs := rfl
      rw [hstep]
      simp only [sumCoeffs, List.sum_cons]
      have hih := ih bs
      unfold sumCoeffs at hih
      omega

theorem sumCoeffs_map_mul (c : ℕ) (P : List ℕ) :
    sumCoeffs (P.map (c * ·)) = c * sumCoeffs P := by
  induction P with
  | nil => simp [sumCoeffs]
  | cons a as ih =>
    unfold sumCoeffs at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; ring

theorem sumCoeffs_polyMulNat (P Q : List ℕ) :
    sumCoeffs (polyMulNat P Q) = sumCoeffs P * sumCoeffs Q := by
  induction P with
  | nil => simp [polyMulNat, sumCoeffs]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyMulNat, sumCoeffs]
    | cons b bs =>
      simp only [polyMulNat, sumCoeffs_polyAddNat, sumCoeffs_map_mul]
      simp only [sumCoeffs, List.sum_cons, Nat.zero_add] at ih ⊢
      rw [ih]; ring

theorem sumCoeffs_polyPowNat (P : List ℕ) (n : ℕ) :
    sumCoeffs (polyPowNat P n) = (sumCoeffs P) ^ n := by
  induction n with
  | zero => simp [polyPowNat, sumCoeffs]
  | succ n ih => rw [polyPowNat, sumCoeffs_polyMulNat, ih, pow_succ']

theorem sumCoeffs_polyElevNatN (k : ℕ) (P : List ℕ) :
    sumCoeffs (polyElevNatN k P) = 2 ^ k * sumCoeffs P := by
  induction k generalizing P with
  | zero => simp [polyElevNatN]
  | succ k ih =>
    rw [polyElevNatN, ih]
    unfold polyElevNat
    rw [sumCoeffs_polyAddNat]
    simp only [sumCoeffs, List.sum_cons, Nat.zero_add]
    rw [pow_succ]; ring

theorem sumCoeffs_tpLo_lt {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) {n1 at_ dt : ℕ}
    (hn : n1 ≤ 19) (ha : at_ ≤ 12) (hd : dt ≤ at_) :
    sumCoeffs (tpLoPolyNat st n1 at_ dt) < 2 ^ 927 := by
  have hD : pDenom4x5 = 4 * st.denom := by rw [hstd.1]; rfl
  have hp_le : sumCoeffs (pPolyNat st) ≤ 4 * pDenom4x5 := by
    unfold pPolyNat sumCoeffs; simp; omega
  have hq_le : sumCoeffs (qPolyNat st) ≤ 4 * pDenom4x5 := by
    unfold qPolyNat sumCoeffs; simp; omega
  have hs_le : sumCoeffs (sPolyNat st) ≤ 2 * sDenom4x5 := by
    rcases hstd with ⟨_, _, _, _, hHiLe⟩
    unfold sPolyNat sumCoeffs sDenom4x5; simp; omega
  have hr_le : sumCoeffs (rPolyNat st) ≤ 2 * sDenom4x5 := by
    unfold rPolyNat sumCoeffs sDenom4x5; simp; omega
  unfold tpLoPolyNat
  rw [sumCoeffs_map_mul, sumCoeffs_polyElevNatN, sumCoeffs_polyMulNat,
      sumCoeffs_polyMulNat, sumCoeffs_polyMulNat, sumCoeffs_polyMulNat,
      sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat]
  have h10 : sumCoeffs [1, 0] = 1 := rfl
  rw [h10, Nat.mul_one]
  calc pDenom4x5 * sDenom4x5 ^ (12 - at_) *
        (2 ^ (13 - at_) * (sumCoeffs (pPolyNat st) ^ n1 * sumCoeffs (qPolyNat st) ^ (19 - n1) *
          (sumCoeffs (sPolyNat st) ^ dt * sumCoeffs (rPolyNat st) ^ (at_ - dt))))
      ≤ pDenom4x5 * sDenom4x5 ^ (12 - at_) *
        (2 ^ (13 - at_) * ((4 * pDenom4x5) ^ n1 * (4 * pDenom4x5) ^ (19 - n1) *
          ((2 * sDenom4x5) ^ dt * (2 * sDenom4x5) ^ (at_ - dt)))) := by
        gcongr
    _ = pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12) := by
        rw [← pow_add, ← pow_add, show n1 + (19 - n1) = 19 by omega,
            show dt + (at_ - dt) = at_ by omega, mul_pow 2 sDenom4x5 at_]
        have h2a : 2 ^ (13 - at_) * 2 ^ at_ = 2 ^ 13 := by
          rw [← pow_add, show 13 - at_ + at_ = 13 by omega]
        have hsa : sDenom4x5 ^ (12 - at_) * sDenom4x5 ^ at_ = sDenom4x5 ^ 12 := by
          rw [← pow_add, show 12 - at_ + at_ = 12 by omega]
        calc pDenom4x5 * sDenom4x5 ^ (12 - at_) * (2 ^ (13 - at_) * ((4 * pDenom4x5) ^ 19 * (2 ^ at_ * sDenom4x5 ^ at_)))
            = pDenom4x5 * (4 * pDenom4x5) ^ 19 * ((2 ^ (13 - at_) * 2 ^ at_) * (sDenom4x5 ^ (12 - at_) * sDenom4x5 ^ at_)) := by ring
          _ = pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12) := by rw [h2a, hsa]
    _ < 2 ^ 927 := by
        have hp : pDenom4x5 < 2 ^ 36 := by unfold pDenom4x5; decide
        have h4p : 4 * pDenom4x5 ≤ 2 ^ 38 := by unfold pDenom4x5; decide
        have hs : sDenom4x5 ≤ 2 ^ 5 := by unfold sDenom4x5; decide
        calc pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12)
            < 2 ^ 36 * (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by
              have hpos : 0 < (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12) := by unfold pDenom4x5 sDenom4x5; positivity
              calc pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12)
                  ≤ pDenom4x5 * (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by gcongr
                _ < 2 ^ 36 * (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by
                    have hpos2 : 0 < (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by positivity
                    have := Nat.mul_lt_mul_of_pos_right hp hpos2
                    linarith
          _ = 2 ^ 831 := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          _ < 2 ^ 927 := Nat.pow_lt_pow_right (by omega) (by omega)

theorem sumCoeffs_tpHi_lt {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) {n1 at_ dt : ℕ}
    (hn : n1 ≤ 19) (ha : at_ ≤ 12) (hd : dt ≤ at_) :
    sumCoeffs (tpHiPolyNat st n1 at_ dt) < 2 ^ 927 := by
  have hD : pDenom4x5 = 4 * st.denom := by rw [hstd.1]; rfl
  have hp_le : sumCoeffs (pPolyNat st) ≤ 4 * pDenom4x5 := by unfold pPolyNat sumCoeffs; simp; omega
  have hq_le : sumCoeffs (qPolyNat st) ≤ 4 * pDenom4x5 := by unfold qPolyNat sumCoeffs; simp; omega
  have hs_le : sumCoeffs (sPolyNat st) ≤ 2 * sDenom4x5 := by
    rcases hstd with ⟨_, _, _, _, hHiLe⟩; unfold sPolyNat sumCoeffs sDenom4x5; simp; omega
  have hr_le : sumCoeffs (rPolyNat st) ≤ 2 * sDenom4x5 := by unfold rPolyNat sumCoeffs sDenom4x5; simp; omega
  unfold tpHiPolyNat
  rw [sumCoeffs_map_mul, sumCoeffs_polyElevNatN, sumCoeffs_polyMulNat,
      sumCoeffs_polyMulNat, sumCoeffs_polyMulNat, sumCoeffs_polyMulNat,
      sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat]
  have h01 : sumCoeffs [0, 1] = 1 := rfl
  rw [h01, Nat.mul_one]
  calc pDenom4x5 * sDenom4x5 ^ (12 - at_) *
        (2 ^ (13 - at_) * (sumCoeffs (pPolyNat st) ^ n1 * sumCoeffs (qPolyNat st) ^ (19 - n1) *
          (sumCoeffs (sPolyNat st) ^ dt * sumCoeffs (rPolyNat st) ^ (at_ - dt))))
      ≤ pDenom4x5 * sDenom4x5 ^ (12 - at_) *
        (2 ^ (13 - at_) * ((4 * pDenom4x5) ^ n1 * (4 * pDenom4x5) ^ (19 - n1) *
          ((2 * sDenom4x5) ^ dt * (2 * sDenom4x5) ^ (at_ - dt)))) := by gcongr
    _ = pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12) := by
        rw [← pow_add, ← pow_add, show n1 + (19 - n1) = 19 by omega,
            show dt + (at_ - dt) = at_ by omega, mul_pow 2 sDenom4x5 at_]
        have h2a : 2 ^ (13 - at_) * 2 ^ at_ = 2 ^ 13 := by
          rw [← pow_add, show 13 - at_ + at_ = 13 by omega]
        have hsa : sDenom4x5 ^ (12 - at_) * sDenom4x5 ^ at_ = sDenom4x5 ^ 12 := by
          rw [← pow_add, show 12 - at_ + at_ = 12 by omega]
        calc pDenom4x5 * sDenom4x5 ^ (12 - at_) * (2 ^ (13 - at_) * ((4 * pDenom4x5) ^ 19 * (2 ^ at_ * sDenom4x5 ^ at_)))
            = pDenom4x5 * (4 * pDenom4x5) ^ 19 * ((2 ^ (13 - at_) * 2 ^ at_) * (sDenom4x5 ^ (12 - at_) * sDenom4x5 ^ at_)) := by ring
          _ = pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12) := by rw [h2a, hsa]
    _ < 2 ^ 927 := by
        have hp : pDenom4x5 < 2 ^ 36 := by unfold pDenom4x5; decide
        have h4p : 4 * pDenom4x5 ≤ 2 ^ 38 := by unfold pDenom4x5; decide
        have hs : sDenom4x5 ≤ 2 ^ 5 := by unfold sDenom4x5; decide
        calc pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12)
            < 2 ^ 36 * (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by
              have hpos : 0 < (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12) := by unfold pDenom4x5 sDenom4x5; positivity
              calc pDenom4x5 * (4 * pDenom4x5) ^ 19 * (2 ^ 13 * sDenom4x5 ^ 12)
                  ≤ pDenom4x5 * (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by gcongr
                _ < 2 ^ 36 * (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by
                    have hpos2 : 0 < (2 ^ 38) ^ 19 * (2 ^ 13 * (2 ^ 5) ^ 12) := by positivity
                    have := Nat.mul_lt_mul_of_pos_right hp hpos2
                    linarith
          _ = 2 ^ 831 := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          _ < 2 ^ 927 := Nat.pow_lt_pow_right (by omega) (by omega)

theorem sumCoeffs_tsLo_lt {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) {n1 at_ dt : ℕ}
    (hn : n1 ≤ 20) (ha1 : 1 ≤ at_) (ha : at_ ≤ 12) (hd : dt ≤ at_ - 1) :
    sumCoeffs (tsLoPolyNat st n1 at_ dt) < 2 ^ 927 := by
  have hD : pDenom4x5 = 4 * st.denom := by rw [hstd.1]; rfl
  have hp_le : sumCoeffs (pPolyNat st) ≤ 4 * pDenom4x5 := by unfold pPolyNat sumCoeffs; simp; omega
  have hq_le : sumCoeffs (qPolyNat st) ≤ 4 * pDenom4x5 := by unfold qPolyNat sumCoeffs; simp; omega
  have hs_le : sumCoeffs (sPolyNat st) ≤ 2 * sDenom4x5 := by
    rcases hstd with ⟨_, _, _, _, hHiLe⟩; unfold sPolyNat sumCoeffs sDenom4x5; simp; omega
  have hr_le : sumCoeffs (rPolyNat st) ≤ 2 * sDenom4x5 := by unfold rPolyNat sumCoeffs sDenom4x5; simp; omega
  unfold tsLoPolyNat
  rw [sumCoeffs_map_mul, sumCoeffs_polyElevNatN, sumCoeffs_polyMulNat,
      sumCoeffs_polyMulNat, sumCoeffs_polyMulNat, sumCoeffs_polyMulNat,
      sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat]
  have h10 : sumCoeffs [1, 0] = 1 := rfl
  rw [h10, Nat.mul_one]
  calc sDenom4x5 ^ (13 - at_) *
        (2 ^ (12 - at_) * (sumCoeffs (pPolyNat st) ^ n1 * sumCoeffs (qPolyNat st) ^ (20 - n1) *
          (sumCoeffs (sPolyNat st) ^ dt * sumCoeffs (rPolyNat st) ^ (at_ - 1 - dt))))
      ≤ sDenom4x5 ^ (13 - at_) *
        (2 ^ (12 - at_) * ((4 * pDenom4x5) ^ n1 * (4 * pDenom4x5) ^ (20 - n1) *
          ((2 * sDenom4x5) ^ dt * (2 * sDenom4x5) ^ (at_ - 1 - dt)))) := by gcongr
    _ = (4 * pDenom4x5) ^ 20 * (2 ^ 11 * sDenom4x5 ^ 12) := by
        rw [← pow_add, ← pow_add, show n1 + (20 - n1) = 20 by omega,
            show dt + (at_ - 1 - dt) = at_ - 1 by omega, mul_pow 2 sDenom4x5 (at_ - 1)]
        have h2a : 2 ^ (12 - at_) * 2 ^ (at_ - 1) = 2 ^ 11 := by
          rw [← pow_add, show 12 - at_ + (at_ - 1) = 11 by omega]
        have hsa : sDenom4x5 ^ (13 - at_) * sDenom4x5 ^ (at_ - 1) = sDenom4x5 ^ 12 := by
          rw [← pow_add, show 13 - at_ + (at_ - 1) = 12 by omega]
        calc sDenom4x5 ^ (13 - at_) * (2 ^ (12 - at_) * ((4 * pDenom4x5) ^ 20 * (2 ^ (at_ - 1) * sDenom4x5 ^ (at_ - 1))))
            = (4 * pDenom4x5) ^ 20 * ((2 ^ (12 - at_) * 2 ^ (at_ - 1)) * (sDenom4x5 ^ (13 - at_) * sDenom4x5 ^ (at_ - 1))) := by ring
          _ = (4 * pDenom4x5) ^ 20 * (2 ^ 11 * sDenom4x5 ^ 12) := by rw [h2a, hsa]
    _ < 2 ^ 927 := by
        have h4p : 4 * pDenom4x5 ≤ 2 ^ 38 := by unfold pDenom4x5; decide
        have hs : sDenom4x5 ≤ 2 ^ 5 := by unfold sDenom4x5; decide
        calc (4 * pDenom4x5) ^ 20 * (2 ^ 11 * sDenom4x5 ^ 12)
            ≤ (2 ^ 38) ^ 20 * (2 ^ 11 * (2 ^ 5) ^ 12) := by gcongr
          _ = 2 ^ 831 := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          _ < 2 ^ 927 := Nat.pow_lt_pow_right (by omega) (by omega)

theorem sumCoeffs_tsHi_lt {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom) {n1 at_ dt : ℕ}
    (hn : n1 ≤ 20) (ha1 : 1 ≤ at_) (ha : at_ ≤ 12) (hd : dt ≤ at_ - 1) :
    sumCoeffs (tsHiPolyNat st n1 at_ dt) < 2 ^ 927 := by
  have hD : pDenom4x5 = 4 * st.denom := by rw [hstd.1]; rfl
  have hp_le : sumCoeffs (pPolyNat st) ≤ 4 * pDenom4x5 := by unfold pPolyNat sumCoeffs; simp; omega
  have hq_le : sumCoeffs (qPolyNat st) ≤ 4 * pDenom4x5 := by unfold qPolyNat sumCoeffs; simp; omega
  have hs_le : sumCoeffs (sPolyNat st) ≤ 2 * sDenom4x5 := by
    rcases hstd with ⟨_, _, _, _, hHiLe⟩; unfold sPolyNat sumCoeffs sDenom4x5; simp; omega
  have hr_le : sumCoeffs (rPolyNat st) ≤ 2 * sDenom4x5 := by unfold rPolyNat sumCoeffs sDenom4x5; simp; omega
  unfold tsHiPolyNat
  rw [sumCoeffs_map_mul, sumCoeffs_polyElevNatN, sumCoeffs_polyMulNat,
      sumCoeffs_polyMulNat, sumCoeffs_polyMulNat, sumCoeffs_polyMulNat,
      sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat, sumCoeffs_polyPowNat]
  have h01 : sumCoeffs [0, 1] = 1 := rfl
  rw [h01, Nat.mul_one]
  calc sDenom4x5 ^ (13 - at_) *
        (2 ^ (12 - at_) * (sumCoeffs (pPolyNat st) ^ n1 * sumCoeffs (qPolyNat st) ^ (20 - n1) *
          (sumCoeffs (sPolyNat st) ^ dt * sumCoeffs (rPolyNat st) ^ (at_ - 1 - dt))))
      ≤ sDenom4x5 ^ (13 - at_) *
        (2 ^ (12 - at_) * ((4 * pDenom4x5) ^ n1 * (4 * pDenom4x5) ^ (20 - n1) *
          ((2 * sDenom4x5) ^ dt * (2 * sDenom4x5) ^ (at_ - 1 - dt)))) := by gcongr
    _ = (4 * pDenom4x5) ^ 20 * (2 ^ 11 * sDenom4x5 ^ 12) := by
        rw [← pow_add, ← pow_add, show n1 + (20 - n1) = 20 by omega,
            show dt + (at_ - 1 - dt) = at_ - 1 by omega, mul_pow 2 sDenom4x5 (at_ - 1)]
        have h2a : 2 ^ (12 - at_) * 2 ^ (at_ - 1) = 2 ^ 11 := by
          rw [← pow_add, show 12 - at_ + (at_ - 1) = 11 by omega]
        have hsa : sDenom4x5 ^ (13 - at_) * sDenom4x5 ^ (at_ - 1) = sDenom4x5 ^ 12 := by
          rw [← pow_add, show 13 - at_ + (at_ - 1) = 12 by omega]
        calc sDenom4x5 ^ (13 - at_) * (2 ^ (12 - at_) * ((4 * pDenom4x5) ^ 20 * (2 ^ (at_ - 1) * sDenom4x5 ^ (at_ - 1))))
            = (4 * pDenom4x5) ^ 20 * ((2 ^ (12 - at_) * 2 ^ (at_ - 1)) * (sDenom4x5 ^ (13 - at_) * sDenom4x5 ^ (at_ - 1))) := by ring
          _ = (4 * pDenom4x5) ^ 20 * (2 ^ 11 * sDenom4x5 ^ 12) := by rw [h2a, hsa]
    _ < 2 ^ 927 := by
        have h4p : 4 * pDenom4x5 ≤ 2 ^ 38 := by unfold pDenom4x5; decide
        have hs : sDenom4x5 ≤ 2 ^ 5 := by unfold sDenom4x5; decide
        calc (4 * pDenom4x5) ^ 20 * (2 ^ 11 * sDenom4x5 ^ 12)
            ≤ (2 ^ 38) ^ 20 * (2 ^ 11 * (2 ^ 5) ^ 12) := by gcongr
          _ = 2 ^ 831 := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          _ < 2 ^ 927 := Nat.pow_lt_pow_right (by omega) (by omega)

/-- Unpack `M` 36-bit coefficients from a packed `Nat` `w`, shifting lane `j` by `qShift[j]`. -/
def unpackScaledPoly : List ℕ → ℕ → List ℕ
  | [], _ => []
  | sh :: shs, w => ((w &&& 0xFFFFFFFFF) <<< sh) :: unpackScaledPoly shs (w >>> 36)

theorem unpackScaledPoly_length (qShift : List ℕ) (w : ℕ) :
    (unpackScaledPoly qShift w).length = qShift.length := by
  induction qShift generalizing w with
  | nil => rfl
  | cons sh shs ih => simp [unpackScaledPoly, ih]

theorem unpackScaledPoly_getD (qShift : List ℕ) (w j : ℕ) (hj : j < qShift.length) :
    (unpackScaledPoly qShift w).getD j 0 = lane 36 j w * 2 ^ (qShift.getD j 0) := by
  induction qShift generalizing w j with
  | nil => simp at hj
  | cons sh shs ih =>
    cases j with
    | zero =>
      simp only [unpackScaledPoly, List.getD_cons_zero, lane_zero, Nat.shiftLeft_eq]
      have hmask : (w &&& 0xFFFFFFFFF) = w % 2 ^ 36 := by
        change w &&& (2 ^ 36 - 1) = w % 2 ^ 36
        exact Nat.and_two_pow_sub_one_eq_mod w 36
      rw [hmask]
    | succ j =>
      simp only [unpackScaledPoly, List.getD_cons_succ]
      rw [ih (w >>> 36) j (Nat.lt_of_succ_lt_succ hj)]
      have hshr : w >>> 36 = w / 2 ^ 36 := Nat.shiftRight_eq_div_pow w 36
      rw [hshr, lane_div_two_pow]

/-- Check degree-`D` lower and upper enclosures `(loW, hiW)` against a Kronecker-packed
degree-52 polynomial `exactK` (`B = 928`). -/
def checkDegDPoly (D : ℕ) (elevK : ℕ) (qShift : List ℕ) (exactK loW hiW : ℕ) : Bool :=
  let loP := unpackScaledPoly qShift loW
  let hiP := unpackScaledPoly qShift hiW
  let loK := kPack 928 loP
  let hiK := kPack 928 hiP
  swarLe 928 53 (loK * elevK) exactK && swarLe 928 53 exactK (hiK * elevK)

theorem evalHomog_map_ofNat (R : List ℕ) (x : ℝ) :
    evalHomog (R.map Int.ofNat) x =
      ∑ m ∈ Finset.range R.length, (R.getD m 0 : ℝ) * (x ^ m * (1 - x) ^ (R.length - 1 - m)) := by
  have hgen : ∀ (L : List ℕ) (k N : ℕ),
      (((L.map Int.ofNat).zipIdx k).map fun p => (p.1 : ℝ) * x ^ p.2 * (1 - x) ^ (N - p.2)).sum =
      ∑ j ∈ Finset.range L.length, (L.getD j 0 : ℝ) * (x ^ (k + j) * (1 - x) ^ (N - (k + j))) := by
    intro L; induction L with
    | nil => intro k N; simp
    | cons u us ih =>
      intro k N
      simp only [List.map_cons, List.zipIdx_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', add_zero, List.getD_cons_zero, List.getD_cons_succ,
        Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [ih (k + 1) N]
      have hsh : ∑ j ∈ Finset.range us.length,
          (us.getD j 0 : ℝ) * (x ^ (k + 1 + j) * (1 - x) ^ (N - (k + 1 + j))) =
          ∑ j ∈ Finset.range us.length,
          (us.getD j 0 : ℝ) * (x ^ (k + (j + 1)) * (1 - x) ^ (N - (k + (j + 1)))) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show k + 1 + j = k + (j + 1) by omega]
      rw [hsh]; ring
  cases R with
  | nil => simp [evalHomog]
  | cons a as =>
    have hstep : evalHomog ((a :: as).map Int.ofNat) x =
        ((((a :: as).map Int.ofNat).zipIdx 0).map fun p => (p.1 : ℝ) * x ^ p.2 * (1 - x) ^ ((a :: as).length - 1 - p.2)).sum := by
      unfold evalHomog; simp
    rw [hstep, hgen (a :: as) 0 ((a :: as).length - 1)]
    simp only [Nat.zero_add]

theorem evalHomog_le_of_coeff_le {P Q : List ℕ} (hlenP : P.length = 53) (hlenQ : Q.length = 53)
    (hle : ∀ m < 53, P.getD m 0 ≤ Q.getD m 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalHomog (P.map Int.ofNat) x ≤ evalHomog (Q.map Int.ofNat) x := by
  rw [evalHomog_map_ofNat, evalHomog_map_ofNat, hlenP, hlenQ]
  apply Finset.sum_le_sum; intro m hm
  have hm53 : m < 53 := Finset.mem_range.mp hm
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast hle m hm53
  · exact mul_nonneg (pow_nonneg hx.1 m) (pow_nonneg (by linarith [hx.2]) (53 - 1 - m))

theorem evalHomog_unpackScaled (qShift : List ℕ) (hpos : 0 < qShift.length) (w : ℕ) (x : ℝ) :
    evalHomog ((unpackScaledPoly qShift w).map Int.ofNat) x =
      ∑ j ∈ Finset.range qShift.length,
        ((lane 36 j w : ℝ) * ((2 ^ (qShift.getD j 0) : ℕ) : ℝ)) *
          (x ^ j * (1 - x) ^ (qShift.length - 1 - j)) := by
  rw [evalHomog_map_ofNat, unpackScaledPoly_length]
  apply Finset.sum_congr rfl; intro j hj
  rw [unpackScaledPoly_getD qShift w j (Finset.mem_range.mp hj)]
  push_cast; ring

/-- Soundness of `checkDegDPoly`: proves both lower and upper degree-`D` homogeneous Bernstein
bounds for `evalHomog (B.map Int.ofNat) x` for all `x ∈ [0, 1]`. -/
theorem checkDegDPoly_sound {D : ℕ} (hD : D ≤ 52) {qShift : List ℕ}
    (hqLen : qShift.length = D + 1) (hqBound : ∀ sh ∈ qShift, sh ≤ 830)
    {B : List ℕ} (hBlen : B.length = 53) (hBsum : sumCoeffs B < 2 ^ 927)
    {loW hiW : ℕ}
    (hchk : checkDegDPoly D ((1 + (1 <<< 928)) ^ (52 - D)) qShift (kPack 928 B) loW hiW = true)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range (D + 1),
      ((lane 36 j loW : ℝ) * ((2 ^ (qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (D - j))) ≤
      evalHomog (B.map Int.ofNat) x ∧
    evalHomog (B.map Int.ofNat) x ≤
    (∑ j ∈ Finset.range (D + 1),
      ((lane 36 j hiW : ℝ) * ((2 ^ (qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (D - j))) := by
  unfold checkDegDPoly at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hlo, hhi⟩ := hchk
  have hsum_unpack : ∀ w, sumCoeffs (unpackScaledPoly qShift w) < 2 ^ 874 := by
    intro w
    have haux : ∀ (qs : List ℕ) (u : ℕ), (∀ s ∈ qs, s ≤ 830) →
        sumCoeffs (unpackScaledPoly qs u) ≤ qs.length * 2 ^ 866 := by
      intro qs; induction qs with
      | nil => intro _ _; simp [unpackScaledPoly, sumCoeffs]
      | cons s ss ih =>
        intro u hs
        simp only [unpackScaledPoly, sumCoeffs, List.sum_cons, List.length_cons]
        have hs0 : s ≤ 830 := hs s List.mem_cons_self
        have hlane : (u &&& 0xFFFFFFFFF) < 2 ^ 36 := by
          change u &&& (2 ^ 36 - 1) < 2 ^ 36
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have hterm : ((u &&& 0xFFFFFFFFF) <<< s) ≤ 2 ^ 866 := by
          rw [Nat.shiftLeft_eq]
          calc (u &&& 0xFFFFFFFFF) * 2 ^ s ≤ 2 ^ 36 * 2 ^ 830 :=
                Nat.mul_le_mul (Nat.le_of_lt hlane) (Nat.pow_le_pow_right (by omega) hs0)
            _ = 2 ^ 866 := by rw [← pow_add]
        have hrest := ih (u >>> 36) (fun t ht => hs t (List.mem_cons_of_mem _ ht))
        unfold sumCoeffs at hrest
        rw [Nat.add_mul, Nat.one_mul]; omega
    calc sumCoeffs (unpackScaledPoly qShift w)
        ≤ qShift.length * 2 ^ 866 := haux qShift w hqBound
      _ ≤ 53 * 2 ^ 866 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 8 * 2 ^ 866 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ 874 := by rw [← pow_add]
  have helev_sum : ∀ w, sumCoeffs (polyElevNatN (52 - D) (unpackScaledPoly qShift w)) < 2 ^ 927 := by
    intro w
    rw [sumCoeffs_polyElevNatN]
    calc 2 ^ (52 - D) * sumCoeffs (unpackScaledPoly qShift w)
        ≤ 2 ^ 52 * sumCoeffs (unpackScaledPoly qShift w) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ < 2 ^ 52 * 2 ^ 874 := Nat.mul_lt_mul_of_pos_left (hsum_unpack w) (by positivity)
      _ = 2 ^ 926 := by rw [← pow_add]
      _ < 2 ^ 927 := Nat.pow_lt_pow_right (by omega) (by omega)
  have helev_len : ∀ w, (polyElevNatN (52 - D) (unpackScaledPoly qShift w)).length = 53 := by
    intro w
    have h1 := polyElevN_length (52 - D) ((unpackScaledPoly qShift w).map Int.ofNat)
    rw [← polyElevNatN_map_ofNat, List.length_map, List.length_map, unpackScaledPoly_length, hqLen] at h1
    omega
  have hk_eq : ∀ w, kPack 928 (unpackScaledPoly qShift w) * (1 + (1 <<< 928)) ^ (52 - D) =
      kPack 928 (polyElevNatN (52 - D) (unpackScaledPoly qShift w)) := by
    intro w; rw [kPack_polyElevNatN, Nat.mul_comm]
  have h927_lt : (2 : ℕ) ^ 927 < 2 ^ 928 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hgetD_lt : ∀ (L : List ℕ) (m : ℕ), sumCoeffs L < 2 ^ 927 → L.getD m 0 < 2 ^ 927 := by
    intro L; induction L with
    | nil => intro m _; simp
    | cons a as ih =>
      intro m hsum
      cases m with
      | zero =>
        simp only [List.getD_cons_zero]
        exact lt_of_le_of_lt (mem_le_sumCoeffs List.mem_cons_self) hsum
      | succ m =>
        simp only [List.getD_cons_succ]
        have hsub : sumCoeffs as ≤ sumCoeffs (a :: as) := by unfold sumCoeffs; simp
        exact ih m (lt_of_le_of_lt hsub hsum)
  have hB_mem : ∀ a ∈ B, a < 2 ^ 927 := fun a ha => lt_of_le_of_lt (mem_le_sumCoeffs ha) hBsum
  have hB_mem928 : ∀ a ∈ B, a < 2 ^ 928 := fun a ha => lt_trans (hB_mem a ha) h927_lt
  have hB_lt : kPack 928 B < 2 ^ (928 * 53) := by
    rw [← hBlen]; exact kPack_lt B hB_mem928
  have hB_lanes : ∀ m < 53, lane 928 m (kPack 928 B) < 2 ^ 927 := by
    intro m _; rw [lane_kPack B hB_mem928 m]; exact hgetD_lt B m hBsum
  have helev_lt : ∀ w, kPack 928 (polyElevNatN (52 - D) (unpackScaledPoly qShift w)) < 2 ^ (928 * 53) := by
    intro w; rw [← helev_len w]
    exact kPack_lt _ (fun a ha => lt_trans (lt_of_le_of_lt (mem_le_sumCoeffs ha) (helev_sum w)) h927_lt)
  have helev_lanes : ∀ w, ∀ m < 53, lane 928 m (kPack 928 (polyElevNatN (52 - D) (unpackScaledPoly qShift w))) < 2 ^ 927 := by
    intro w m _
    have hmem928 : ∀ a ∈ polyElevNatN (52 - D) (unpackScaledPoly qShift w), a < 2 ^ 928 :=
      fun a ha => lt_trans (lt_of_le_of_lt (mem_le_sumCoeffs ha) (helev_sum w)) h927_lt
    rw [lane_kPack _ hmem928 m]
    exact hgetD_lt _ m (helev_sum w)
  rw [hk_eq loW] at hlo
  rw [hk_eq hiW] at hhi
  have hlo_le := lane_le_of_swarLe (L := 928) (by omega) (helev_lt loW) hB_lt (helev_lanes loW) hB_lanes hlo
  have hhi_le := lane_le_of_swarLe (L := 928) (by omega) hB_lt (helev_lt hiW) hB_lanes (helev_lanes hiW) hhi
  have hlo_coeff : ∀ m < 53, (polyElevNatN (52 - D) (unpackScaledPoly qShift loW)).getD m 0 ≤ B.getD m 0 := by
    intro m hm
    have h1 := hlo_le m hm
    have hmem928 : ∀ a ∈ polyElevNatN (52 - D) (unpackScaledPoly qShift loW), a < 2 ^ 928 :=
      fun a ha => lt_trans (lt_of_le_of_lt (mem_le_sumCoeffs ha) (helev_sum loW)) h927_lt
    rwa [lane_kPack _ hmem928 m, lane_kPack B hB_mem928 m] at h1
  have hhi_coeff : ∀ m < 53, B.getD m 0 ≤ (polyElevNatN (52 - D) (unpackScaledPoly qShift hiW)).getD m 0 := by
    intro m hm
    have h1 := hhi_le m hm
    have hmem928 : ∀ a ∈ polyElevNatN (52 - D) (unpackScaledPoly qShift hiW), a < 2 ^ 928 :=
      fun a ha => lt_trans (lt_of_le_of_lt (mem_le_sumCoeffs ha) (helev_sum hiW)) h927_lt
    rwa [lane_kPack B hB_mem928 m, lane_kPack _ hmem928 m] at h1
  have hlo_ev := evalHomog_le_of_coeff_le (helev_len loW) hBlen hlo_coeff hx
  have hhi_ev := evalHomog_le_of_coeff_le hBlen (helev_len hiW) hhi_coeff hx
  have hne : ∀ w, (unpackScaledPoly qShift w).map Int.ofNat ≠ [] := by
    intro w h; have := congrArg List.length h; simp [unpackScaledPoly_length, hqLen] at this
  rw [polyElevNatN_map_ofNat, evalHomog_elevN (52 - D) (hne loW),
      evalHomog_unpackScaled qShift (by omega) loW x, hqLen] at hlo_ev
  rw [polyElevNatN_map_ofNat, evalHomog_elevN (52 - D) (hne hiW),
      evalHomog_unpackScaled qShift (by omega) hiW x, hqLen] at hhi_ev
  simpa using And.intro hlo_ev hhi_ev

/-! ### Part 3: Degree-`D` Per-Step Basis Tables & Run Evaluation Bound -/

/-- Packed degree-`D` basis tables for one `QuadStep4x5` step.
Each lookup returns a 36-bit-per-lane packed `Nat` of `D + 1` coefficients. -/
structure DegDBasis where
  D : ℕ
  qShift : List ℕ
  tpLoL : Vec21 (Vec13 (Vec13 ℕ))
  tpLoU : Vec21 (Vec13 (Vec13 ℕ))
  tpHiL : Vec21 (Vec13 (Vec13 ℕ))
  tpHiU : Vec21 (Vec13 (Vec13 ℕ))
  tsLoL : Vec21 (Vec13 (Vec13 ℕ))
  tsLoU : Vec21 (Vec13 (Vec13 ℕ))
  tsHiL : Vec21 (Vec13 (Vec13 ℕ))
  tsHiU : Vec21 (Vec13 (Vec13 ℕ))

def lookup3 {α : Type} (t : Vec21 (Vec13 (Vec13 α))) (n1 at_ dt : ℕ) : α :=
  ((t.get n1).get at_).get dt

/-- Build `List ℕ` of powers `[1, b, b^2, ..., b^n]`. -/
def mkPowList (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur => cur :: mkPowList b k (cur * b)

theorem mkPowList_getD (b : ℕ) : ∀ k cur j, j < k →
    (mkPowList b k cur).getD j 0 = cur * b ^ j := by
  intro k; induction k with
  | zero => intro _ _ hj; omega
  | succ k ih =>
    intro cur j hj
    cases j with
    | zero => simp [mkPowList]
    | succ j =>
      simp only [mkPowList, List.getD_cons_succ]
      rw [ih (cur * b) j (Nat.lt_of_succ_lt_succ hj), pow_succ']; ring

def checkAllDtTp (D elevK : ℕ) (qShift : List ℕ) (sc pqK : ℕ)
    (sPows rPows : List ℕ) (at_ : ℕ)
    (loL1 loU1 hiL1 hiU1 : Vec13 ℕ) : ℕ → Bool
  | 0 => true
  | dt + 1 =>
    let srK := sPows.getD dt 0 * rPows.getD (at_ - dt) 0
    let baseK := pqK * srK
    let loK := sc * baseK * ((1 + (1 <<< 928)) ^ (13 - at_))
    let hiK := loK <<< 928
    checkDegDPoly D elevK qShift loK (loL1.get dt) (loU1.get dt) &&
    checkDegDPoly D elevK qShift hiK (hiL1.get dt) (hiU1.get dt) &&
    checkAllDtTp D elevK qShift sc pqK sPows rPows at_ loL1 loU1 hiL1 hiU1 dt

def checkAllAtTp (D elevK : ℕ) (qShift : List ℕ) (pqK : ℕ)
    (sPows rPows : List ℕ)
    (loL2 loU2 hiL2 hiU2 : Vec13 (Vec13 ℕ)) : ℕ → Bool
  | 0 => true
  | at_ + 1 =>
    let sc := pDenom4x5 * sDenom4x5 ^ (12 - at_)
    checkAllDtTp D elevK qShift sc pqK sPows rPows at_
      (loL2.get at_) (loU2.get at_) (hiL2.get at_) (hiU2.get at_) (at_ + 1) &&
    checkAllAtTp D elevK qShift pqK sPows rPows loL2 loU2 hiL2 hiU2 at_

def checkAllN1Tp (D elevK : ℕ) (qShift : List ℕ)
    (pPows qPows sPows rPows : List ℕ)
    (loL loU hiL hiU : Vec21 (Vec13 (Vec13 ℕ))) : ℕ → Bool
  | 0 => true
  | n1 + 1 =>
    let pqK := pPows.getD n1 0 * qPows.getD (19 - n1) 0
    checkAllAtTp D elevK qShift pqK sPows rPows
      (loL.get n1) (loU.get n1) (hiL.get n1) (hiU.get n1) 13 &&
    checkAllN1Tp D elevK qShift pPows qPows sPows rPows loL loU hiL hiU n1

def checkAllDtTs (D elevK : ℕ) (qShift : List ℕ) (sc pqK : ℕ)
    (sPows rPows : List ℕ) (at_ : ℕ)
    (loL1 loU1 hiL1 hiU1 : Vec13 ℕ) : ℕ → Bool
  | 0 => true
  | dt + 1 =>
    let srK := sPows.getD dt 0 * rPows.getD (at_ - 1 - dt) 0
    let baseK := pqK * srK
    let loK := sc * baseK * ((1 + (1 <<< 928)) ^ (12 - at_))
    let hiK := loK <<< 928
    checkDegDPoly D elevK qShift loK (loL1.get dt) (loU1.get dt) &&
    checkDegDPoly D elevK qShift hiK (hiL1.get dt) (hiU1.get dt) &&
    checkAllDtTs D elevK qShift sc pqK sPows rPows at_ loL1 loU1 hiL1 hiU1 dt

def checkAllAtTs (D elevK : ℕ) (qShift : List ℕ) (pqK : ℕ)
    (sPows rPows : List ℕ)
    (loL2 loU2 hiL2 hiU2 : Vec13 (Vec13 ℕ)) : ℕ → Bool
  | 0 => true
  | 1 => true
  | at_ + 1 =>
    let sc := sDenom4x5 ^ (13 - at_)
    checkAllDtTs D elevK qShift sc pqK sPows rPows at_
      (loL2.get at_) (loU2.get at_) (hiL2.get at_) (hiU2.get at_) at_ &&
    checkAllAtTs D elevK qShift pqK sPows rPows loL2 loU2 hiL2 hiU2 at_

def checkAllN1Ts (D elevK : ℕ) (qShift : List ℕ)
    (pPows qPows sPows rPows : List ℕ)
    (loL loU hiL hiU : Vec21 (Vec13 (Vec13 ℕ))) : ℕ → Bool
  | 0 => true
  | n1 + 1 =>
    let pqK := pPows.getD n1 0 * qPows.getD (20 - n1) 0
    checkAllAtTs D elevK qShift pqK sPows rPows
      (loL.get n1) (loU.get n1) (hiL.get n1) (hiU.get n1) 13 &&
    checkAllN1Ts D elevK qShift pPows qPows sPows rPows loL loU hiL hiU n1

/-- Fast Kronecker `B = 928` checker for all 1,820 degree-`D` basis enclosures of `st`. -/
def checkDegDBasis (st : QuadStep4x5) (b : DegDBasis) : Bool :=
  let elevK := (1 + (1 <<< 928)) ^ (52 - b.D)
  let pPows := mkPowList (kPack 928 (pPolyNat st)) 21 1
  let qPows := mkPowList (kPack 928 (qPolyNat st)) 21 1
  let sPows := mkPowList (kPack 928 (sPolyNat st)) 13 1
  let rPows := mkPowList (kPack 928 (rPolyNat st)) 13 1
  decide (b.D ≤ 52) &&
  decide (b.qShift.length = b.D + 1) &&
  b.qShift.all (· ≤ 830) &&
  checkAllN1Tp b.D elevK b.qShift pPows qPows sPows rPows b.tpLoL b.tpLoU b.tpHiL b.tpHiU 20 &&
  checkAllN1Ts b.D elevK b.qShift pPows qPows sPows rPows b.tsLoL b.tsLoU b.tsHiL b.tsHiU 21

/-- Per-mode non-negative positive/negative coefficients of a run `(key, len, sums)` under `DegDBasis`. -/
def runPosMode (st : QuadStep4x5) (b : DegDBasis) (run : ℕ × ℕ × ℕ) (j : ℕ) : ℕ :=
  let key := run.1
  let sums := run.2.2
  let n1 := runN1 key
  let at_ := runAt key
  let dt := runDt key
  let sM := lane 16 0 sums
  let dLoS := lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
              lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3
  let dHiS := lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
              lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3
  (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    sM * st.cLo * lane 36 j (lookup3 b.tpLoU n1 at_ dt) +
    sM * st.cHi * lane 36 j (lookup3 b.tpHiU n1 at_ dt)
   else 0) +
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
    dLoS * lane 36 j (lookup3 b.tsLoU n1 at_ dt) +
    dHiS * lane 36 j (lookup3 b.tsHiU n1 at_ dt)
   else 0) +
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
    dLoS * lane 36 j (lookup3 b.tsLoU n1 at_ (dt - 1)) +
    dHiS * lane 36 j (lookup3 b.tsHiU n1 at_ (dt - 1))
   else 0)

def runNegMode (st : QuadStep4x5) (b : DegDBasis) (run : ℕ × ℕ × ℕ) (j : ℕ) : ℕ :=
  let key := run.1
  let sums := run.2.2
  let n1 := runN1 key
  let at_ := runAt key
  let dt := runDt key
  let cLoS := lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
              lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5
  let cHiS := lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
              lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5
  let aLoS := lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 +
              lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3
  let aHiS := lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 +
              lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3
  (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    cLoS * lane 36 j (lookup3 b.tpLoL n1 at_ dt) +
    cHiS * lane 36 j (lookup3 b.tpHiL n1 at_ dt)
   else 0) +
  (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    cLoS * lane 36 j (lookup3 b.tpLoL (n1 - 1) at_ dt) +
    cHiS * lane 36 j (lookup3 b.tpHiL (n1 - 1) at_ dt)
   else 0) +
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
    aLoS * lane 36 j (lookup3 b.tsLoL n1 at_ dt) +
    aHiS * lane 36 j (lookup3 b.tsHiL n1 at_ dt)
   else 0)

private theorem kPack_tpLo_eq (st : QuadStep4x5) (n1 at_ dt : ℕ) :
    kPack 928 (tpLoPolyNat st n1 at_ dt) =
      (pDenom4x5 * sDenom4x5 ^ (12 - at_)) *
      ((kPack 928 (pPolyNat st) ^ n1 * kPack 928 (qPolyNat st) ^ (19 - n1)) *
       (kPack 928 (sPolyNat st) ^ dt * kPack 928 (rPolyNat st) ^ (at_ - dt))) *
      (1 + (1 <<< 928)) ^ (13 - at_) := by
  unfold tpLoPolyNat
  rw [kPack_map_mul, kPack_polyElevNatN, kPack_polyMulNat, kPack_polyMulNat,
      kPack_polyMulNat, kPack_polyMulNat, kPack_polyPowNat, kPack_polyPowNat,
      kPack_polyPowNat, kPack_polyPowNat]
  have h10 : kPack 928 [1, 0] = 1 := by simp [kPack]
  rw [h10, Nat.mul_one]; ring

private theorem kPack_tpHi_eq (st : QuadStep4x5) (n1 at_ dt : ℕ) :
    kPack 928 (tpHiPolyNat st n1 at_ dt) =
      kPack 928 (tpLoPolyNat st n1 at_ dt) <<< 928 := by
  unfold tpHiPolyNat tpLoPolyNat
  rw [kPack_map_mul, kPack_map_mul, kPack_polyElevNatN, kPack_polyElevNatN,
      kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat,
      kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat]
  have h10 : kPack 928 [1, 0] = 1 := by simp [kPack]
  have h01 : kPack 928 [0, 1] = 2 ^ 928 := by simp [kPack, Nat.shiftLeft_eq]
  simp only [h10, h01, Nat.shiftLeft_eq]; ring

private theorem kPack_tsLo_eq (st : QuadStep4x5) (n1 at_ dt : ℕ) :
    kPack 928 (tsLoPolyNat st n1 at_ dt) =
      (sDenom4x5 ^ (13 - at_)) *
      ((kPack 928 (pPolyNat st) ^ n1 * kPack 928 (qPolyNat st) ^ (20 - n1)) *
       (kPack 928 (sPolyNat st) ^ dt * kPack 928 (rPolyNat st) ^ (at_ - 1 - dt))) *
      (1 + (1 <<< 928)) ^ (12 - at_) := by
  unfold tsLoPolyNat
  rw [kPack_map_mul, kPack_polyElevNatN, kPack_polyMulNat, kPack_polyMulNat,
      kPack_polyMulNat, kPack_polyMulNat, kPack_polyPowNat, kPack_polyPowNat,
      kPack_polyPowNat, kPack_polyPowNat]
  have h10 : kPack 928 [1, 0] = 1 := by simp [kPack]
  rw [h10, Nat.mul_one]; ring

private theorem kPack_tsHi_eq (st : QuadStep4x5) (n1 at_ dt : ℕ) :
    kPack 928 (tsHiPolyNat st n1 at_ dt) =
      kPack 928 (tsLoPolyNat st n1 at_ dt) <<< 928 := by
  unfold tsHiPolyNat tsLoPolyNat
  rw [kPack_map_mul, kPack_map_mul, kPack_polyElevNatN, kPack_polyElevNatN,
      kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat,
      kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat, kPack_polyMulNat]
  have h10 : kPack 928 [1, 0] = 1 := by simp [kPack]
  have h01 : kPack 928 [0, 1] = 2 ^ 928 := by simp [kPack, Nat.shiftLeft_eq]
  simp only [h10, h01, Nat.shiftLeft_eq]; ring

private theorem checkAllDtTp_extract {D elevK : ℕ} {qShift : List ℕ} {sc pqK : ℕ}
    {sPows rPows : List ℕ} {at_ : ℕ} {loL1 loU1 hiL1 hiU1 : Vec13 ℕ} :
    ∀ k, checkAllDtTp D elevK qShift sc pqK sPows rPows at_ loL1 loU1 hiL1 hiU1 k = true →
      ∀ dt < k,
        let loK := sc * (pqK * (sPows.getD dt 0 * rPows.getD (at_ - dt) 0)) * ((1 + (1 <<< 928)) ^ (13 - at_))
        checkDegDPoly D elevK qShift loK (loL1.get dt) (loU1.get dt) = true ∧
        checkDegDPoly D elevK qShift (loK <<< 928) (hiL1.get dt) (hiU1.get dt) = true := by
  intro k; induction k with
  | zero => intro _ dt hdt; omega
  | succ k ih =>
    intro h dt hdt
    unfold checkAllDtTp at h; simp only [Bool.and_eq_true] at h
    by_cases he : dt = k
    · subst he; exact ⟨h.1.1, h.1.2⟩
    · exact ih h.2 dt (by omega)

private theorem checkAllAtTp_extract {D elevK : ℕ} {qShift : List ℕ} {pqK : ℕ}
    {sPows rPows : List ℕ} {loL2 loU2 hiL2 hiU2 : Vec13 (Vec13 ℕ)} :
    ∀ k, checkAllAtTp D elevK qShift pqK sPows rPows loL2 loU2 hiL2 hiU2 k = true →
      ∀ at_ < k, ∀ dt ≤ at_,
        let loK := (pDenom4x5 * sDenom4x5 ^ (12 - at_)) *
          (pqK * (sPows.getD dt 0 * rPows.getD (at_ - dt) 0)) * ((1 + (1 <<< 928)) ^ (13 - at_))
        checkDegDPoly D elevK qShift loK ((loL2.get at_).get dt) ((loU2.get at_).get dt) = true ∧
        checkDegDPoly D elevK qShift (loK <<< 928) ((hiL2.get at_).get dt) ((hiU2.get at_).get dt) = true := by
  intro k; induction k with
  | zero => intro _ at_ hat; omega
  | succ k ih =>
    intro h at_ hat dt hdt
    unfold checkAllAtTp at h; simp only [Bool.and_eq_true] at h
    by_cases he : at_ = k
    · subst he; exact checkAllDtTp_extract (at_ + 1) h.1 dt (by omega)
    · exact ih h.2 at_ (by omega) dt hdt

private theorem checkAllN1Tp_extract {D elevK : ℕ} {qShift : List ℕ}
    {pPows qPows sPows rPows : List ℕ} {loL loU hiL hiU : Vec21 (Vec13 (Vec13 ℕ))} :
    ∀ k, checkAllN1Tp D elevK qShift pPows qPows sPows rPows loL loU hiL hiU k = true →
      ∀ n1 < k, ∀ at_ ≤ 12, ∀ dt ≤ at_,
        let loK := (pDenom4x5 * sDenom4x5 ^ (12 - at_)) *
          ((pPows.getD n1 0 * qPows.getD (19 - n1) 0) *
           (sPows.getD dt 0 * rPows.getD (at_ - dt) 0)) * ((1 + (1 <<< 928)) ^ (13 - at_))
        checkDegDPoly D elevK qShift loK (lookup3 loL n1 at_ dt) (lookup3 loU n1 at_ dt) = true ∧
        checkDegDPoly D elevK qShift (loK <<< 928) (lookup3 hiL n1 at_ dt) (lookup3 hiU n1 at_ dt) = true := by
  intro k; induction k with
  | zero => intro _ n1 hn1; omega
  | succ k ih =>
    intro h n1 hn1 at_ hat dt hdt
    unfold checkAllN1Tp at h; simp only [Bool.and_eq_true] at h
    by_cases he : n1 = k
    · subst he; exact checkAllAtTp_extract 13 h.1 at_ (by omega) dt hdt
    · exact ih h.2 n1 (by omega) at_ hat dt hdt

private theorem checkAllDtTs_extract {D elevK : ℕ} {qShift : List ℕ} {sc pqK : ℕ}
    {sPows rPows : List ℕ} {at_ : ℕ} {loL1 loU1 hiL1 hiU1 : Vec13 ℕ} :
    ∀ k, checkAllDtTs D elevK qShift sc pqK sPows rPows at_ loL1 loU1 hiL1 hiU1 k = true →
      ∀ dt < k,
        let loK := sc * (pqK * (sPows.getD dt 0 * rPows.getD (at_ - 1 - dt) 0)) * ((1 + (1 <<< 928)) ^ (12 - at_))
        checkDegDPoly D elevK qShift loK (loL1.get dt) (loU1.get dt) = true ∧
        checkDegDPoly D elevK qShift (loK <<< 928) (hiL1.get dt) (hiU1.get dt) = true := by
  intro k; induction k with
  | zero => intro _ dt hdt; omega
  | succ k ih =>
    intro h dt hdt
    unfold checkAllDtTs at h; simp only [Bool.and_eq_true] at h
    by_cases he : dt = k
    · subst he; exact ⟨h.1.1, h.1.2⟩
    · exact ih h.2 dt (by omega)

private theorem checkAllAtTs_extract {D elevK : ℕ} {qShift : List ℕ} {pqK : ℕ}
    {sPows rPows : List ℕ} {loL2 loU2 hiL2 hiU2 : Vec13 (Vec13 ℕ)} :
    ∀ k, checkAllAtTs D elevK qShift pqK sPows rPows loL2 loU2 hiL2 hiU2 k = true →
      ∀ at_ < k, 1 ≤ at_ → ∀ dt < at_,
        let loK := (sDenom4x5 ^ (13 - at_)) *
          (pqK * (sPows.getD dt 0 * rPows.getD (at_ - 1 - dt) 0)) * ((1 + (1 <<< 928)) ^ (12 - at_))
        checkDegDPoly D elevK qShift loK ((loL2.get at_).get dt) ((loU2.get at_).get dt) = true ∧
        checkDegDPoly D elevK qShift (loK <<< 928) ((hiL2.get at_).get dt) ((hiU2.get at_).get dt) = true := by
  intro k; induction k with
  | zero => intro _ at_ hat; omega
  | succ k ih =>
    cases k with
    | zero => intro _ at_ hat ha1; omega
    | succ k' =>
      intro h at_ hat ha1 dt hdt
      unfold checkAllAtTs at h; simp only [Bool.and_eq_true] at h
      by_cases he : at_ = k' + 1
      · subst he; exact checkAllDtTs_extract (k' + 1) h.1 dt hdt
      · exact ih h.2 at_ (by omega) ha1 dt hdt

private theorem checkAllN1Ts_extract {D elevK : ℕ} {qShift : List ℕ}
    {pPows qPows sPows rPows : List ℕ} {loL loU hiL hiU : Vec21 (Vec13 (Vec13 ℕ))} :
    ∀ k, checkAllN1Ts D elevK qShift pPows qPows sPows rPows loL loU hiL hiU k = true →
      ∀ n1 < k, ∀ at_ ≤ 12, 1 ≤ at_ → ∀ dt < at_,
        let loK := (sDenom4x5 ^ (13 - at_)) *
          ((pPows.getD n1 0 * qPows.getD (20 - n1) 0) *
           (sPows.getD dt 0 * rPows.getD (at_ - 1 - dt) 0)) * ((1 + (1 <<< 928)) ^ (12 - at_))
        checkDegDPoly D elevK qShift loK (lookup3 loL n1 at_ dt) (lookup3 loU n1 at_ dt) = true ∧
        checkDegDPoly D elevK qShift (loK <<< 928) (lookup3 hiL n1 at_ dt) (lookup3 hiU n1 at_ dt) = true := by
  intro k; induction k with
  | zero => intro _ n1 hn1; omega
  | succ k ih =>
    intro h n1 hn1 at_ hat ha1 dt hdt
    unfold checkAllN1Ts at h; simp only [Bool.and_eq_true] at h
    by_cases he : n1 = k
    · subst he; exact checkAllAtTs_extract 13 h.1 at_ (by omega) ha1 dt hdt
    · exact ih h.2 n1 (by omega) at_ hat ha1 dt hdt

/-- **Soundness of `checkDegDBasis`**: for every run `run` and `x ∈ [0, 1]`, `runEval4x5`
is upper-bounded by the degree-`D` homogeneous Bernstein sum of `runPosMode - runNegMode`. -/
theorem runEval4x5_le_degD {orbCodeTree : BTree ℕ} {g : TileCfg 4 5 → ℝ}
    (hg0 : ∀ τ, 0 ≤ g τ) {st : QuadStep4x5} (hstd : IsStdGrid st)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom)
    {b : DegDBasis} (hbasis : checkDegDBasis st b = true)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (run : ℕ × ℕ × ℕ) :
    runEval4x5 orbCodeTree g (stepΦm st x) (stepΦc st x) (stepΦa st x) (stepΦd st x) run ≤
      orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid run.1)) *
        ∑ j ∈ Finset.range (b.D + 1),
          ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ)) *
            ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ) * (x ^ j * (1 - x) ^ (b.D - j)) := by
  unfold checkDegDBasis at hbasis
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbasis
  obtain ⟨⟨⟨⟨hD, hqLen⟩, hqBound⟩, htp⟩, hts⟩ := hbasis
  have htp_b := fun n1 at_ dt (hn : n1 ≤ 19) (ha : at_ ≤ 12) (hd : dt ≤ at_) => by
    have h := checkAllN1Tp_extract 20 htp n1 (by omega) at_ ha dt hd
    rw [mkPowList_getD _ 21 1 n1 (by omega), mkPowList_getD _ 21 1 (19 - n1) (by omega),
        mkPowList_getD _ 13 1 dt (by omega), mkPowList_getD _ 13 1 (at_ - dt) (by omega)] at h
    simp only [Nat.one_mul] at h
    rw [← kPack_tpLo_eq st n1 at_ dt, ← kPack_tpHi_eq st n1 at_ dt] at h
    have hlenLo : (tpLoPolyNat st n1 at_ dt).length = 53 := by
      have := tpLoPoly_length st hn ha hd
      rwa [← tpLoPolyNat_map hstd hpLo_eq hpLo_le, List.length_map] at this
    have hlenHi : (tpHiPolyNat st n1 at_ dt).length = 53 := by
      have := tpHiPoly_length st hn ha hd
      rwa [← tpHiPolyNat_map hstd hpLo_eq hpLo_le, List.length_map] at this
    have hlo := checkDegDPoly_sound hD hqLen hqBound hlenLo
      (sumCoeffs_tpLo_lt hstd hpLo_eq hpLo_le hn ha hd) h.1 hx
    have hhi := checkDegDPoly_sound hD hqLen hqBound hlenHi
      (sumCoeffs_tpHi_lt hstd hpLo_eq hpLo_le hn ha hd) h.2 hx
    rw [tpLoPolyNat_map hstd hpLo_eq hpLo_le] at hlo
    rw [tpHiPolyNat_map hstd hpLo_eq hpLo_le] at hhi
    exact And.intro hlo hhi
  have hts_b := fun n1 at_ dt (hn : n1 ≤ 20) (ha1 : 1 ≤ at_) (ha : at_ ≤ 12) (hd : dt < at_) => by
    have h := checkAllN1Ts_extract 21 hts n1 (by omega) at_ ha ha1 dt hd
    rw [mkPowList_getD _ 21 1 n1 (by omega), mkPowList_getD _ 21 1 (20 - n1) (by omega),
        mkPowList_getD _ 13 1 dt (by omega), mkPowList_getD _ 13 1 (at_ - 1 - dt) (by omega)] at h
    simp only [Nat.one_mul] at h
    rw [← kPack_tsLo_eq st n1 at_ dt, ← kPack_tsHi_eq st n1 at_ dt] at h
    have hlenLo : (tsLoPolyNat st n1 at_ dt).length = 53 := by
      have := tsLoPoly_length st hn ha1 ha (Nat.le_sub_one_of_lt hd)
      rwa [← tsLoPolyNat_map hstd hpLo_eq hpLo_le, List.length_map] at this
    have hlenHi : (tsHiPolyNat st n1 at_ dt).length = 53 := by
      have := tsHiPoly_length st hn ha1 ha (Nat.le_sub_one_of_lt hd)
      rwa [← tsHiPolyNat_map hstd hpLo_eq hpLo_le, List.length_map] at this
    have hlo := checkDegDPoly_sound hD hqLen hqBound hlenLo
      (sumCoeffs_tsLo_lt hstd hpLo_eq hpLo_le hn ha1 ha (by omega)) h.1 hx
    have hhi := checkDegDPoly_sound hD hqLen hqBound hlenHi
      (sumCoeffs_tsHi_lt hstd hpLo_eq hpLo_le hn ha1 ha (by omega)) h.2 hx
    rw [tsLoPolyNat_map hstd hpLo_eq hpLo_le] at hlo
    rw [tsHiPolyNat_map hstd hpLo_eq hpLo_le] at hhi
    exact And.intro hlo hhi
  -- Unfold `runEval4x5` and bound each term using `htp_b` and `hts_b`
  unfold runEval4x5 stepΦm stepΦc stepΦa stepΦd
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (orbitVal_nonneg hg0 _)
  set key := run.1
  set sums := run.2.2
  set n1 := runN1 key
  set at_ := runAt key
  set dt := runDt key
  set W : ℕ → ℝ := fun j => ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ) * (x ^ j * (1 - x) ^ (b.D - j))
  -- Helper: distribute scalar into degree-D sum
  have hdist : ∀ (c : ℕ) (w : ℕ),
      (c : ℝ) * ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j w : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) =
      ∑ j ∈ Finset.range (b.D + 1), (((c * lane 36 j w : ℕ) : ℝ)) * W j := by
    intro c w; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    dsimp only [W]; push_cast; ring
  -- Expand RHS into the 4 conditional blocks matching `runPosMode` and `runNegMode`
  have hrhs : ∑ j ∈ Finset.range (b.D + 1),
      ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ)) * W j =
    (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      ((lane 16 0 sums * st.cLo : ℕ) : ℝ) * ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpLoU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) +
      ((lane 16 0 sums * st.cHi : ℕ) : ℝ) * ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpHiU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 + lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpLoL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 + lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpHiL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) +
    (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      -((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 + lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpLoL (n1 - 1) at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 + lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpHiL (n1 - 1) at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) +
    (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
      ((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 + lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsLoU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) +
      ((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 + lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsHiU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 + lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsLoL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 + lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsHiL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) +
    (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
      ((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 + lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsLoU n1 at_ (dt - 1)) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) +
      ((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 + lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsHiU n1 at_ (dt - 1)) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) := by
    have hdist' : ∀ (c : ℕ) (w : ℕ),
        (c : ℝ) * ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j w : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) =
        ∑ j ∈ Finset.range (b.D + 1), (((c * lane 36 j w : ℕ) : ℝ)) * W j := hdist
    have hif_sum : ∀ (P : Prop) [Decidable P] (F : ℕ → ℝ),
        (if P then ∑ j ∈ Finset.range (b.D + 1), F j else 0) =
        ∑ j ∈ Finset.range (b.D + 1), (if P then F j else 0) := by
      intro P _ F; split_ifs <;> simp
    simp only [neg_mul, hdist', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    simp only [hif_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [runPosMode, runNegMode, key, sums, n1, at_, dt]
    split_ifs <;> push_cast <;> ring
  have hrhs' : ∑ j ∈ Finset.range (b.D + 1), ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ)) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ) * (x ^ j * (1 - x) ^ (b.D - j)) = ∑ j ∈ Finset.range (b.D + 1), ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ)) * W j := by apply Finset.sum_congr rfl; intro j _; dsimp only [W]; ring
  rw [hrhs', hrhs]
  -- Compare each of the 4 blocks term-by-term
  have hsum6 : ∀ (c : Fin 6 → ℕ) (v1 v2 : ℝ),
      ∑ i : Fin 6, (lane 16 (1 + i.val) sums : ℝ) * ((c i : ℝ) * v1 + (st.uHi i : ℝ) * v2) =
      ((lane 16 1 sums * c 0 + lane 16 2 sums * c 1 + lane 16 3 sums * c 2 +
        lane 16 4 sums * c 3 + lane 16 5 sums * c 4 + lane 16 6 sums * c 5 : ℕ) : ℝ) * v1 +
      ((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
        lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ) * v2 := by
    intro c v1 v2
    rw [Fin.sum_univ_six]
    change (lane 16 1 sums : ℝ) * ((c 0 : ℝ) * v1 + (st.uHi 0 : ℝ) * v2) +
           (lane 16 2 sums : ℝ) * ((c 1 : ℝ) * v1 + (st.uHi 1 : ℝ) * v2) +
           (lane 16 3 sums : ℝ) * ((c 2 : ℝ) * v1 + (st.uHi 2 : ℝ) * v2) +
           (lane 16 4 sums : ℝ) * ((c 3 : ℝ) * v1 + (st.uHi 3 : ℝ) * v2) +
           (lane 16 5 sums : ℝ) * ((c 4 : ℝ) * v1 + (st.uHi 4 : ℝ) * v2) +
           (lane 16 6 sums : ℝ) * ((c 5 : ℝ) * v1 + (st.uHi 5 : ℝ) * v2) = _
    push_cast; ring
  have hsum4_7 : ∀ (v1 v2 : ℝ),
      ∑ j : Fin 4, (lane 16 (7 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * v1 + (st.wHi j : ℝ) * v2) =
      ((lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 + lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3 : ℕ) : ℝ) * v1 +
      ((lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 + lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3 : ℕ) : ℝ) * v2 := by
    intro v1 v2
    rw [Fin.sum_univ_four]
    change (lane 16 7 sums : ℝ) * ((st.wLo 0 : ℝ) * v1 + (st.wHi 0 : ℝ) * v2) +
           (lane 16 8 sums : ℝ) * ((st.wLo 1 : ℝ) * v1 + (st.wHi 1 : ℝ) * v2) +
           (lane 16 9 sums : ℝ) * ((st.wLo 2 : ℝ) * v1 + (st.wHi 2 : ℝ) * v2) +
           (lane 16 10 sums : ℝ) * ((st.wLo 3 : ℝ) * v1 + (st.wHi 3 : ℝ) * v2) = _
    push_cast; ring
  have hsum4_11 : ∀ (v1 v2 : ℝ),
      ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * v1 + (st.wHi j : ℝ) * v2) =
      ((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 + lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ) * v1 +
      ((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 + lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ) * v2 := by
    intro v1 v2
    rw [Fin.sum_univ_four]
    change (lane 16 11 sums : ℝ) * ((st.wLo 0 : ℝ) * v1 + (st.wHi 0 : ℝ) * v2) +
           (lane 16 12 sums : ℝ) * ((st.wLo 1 : ℝ) * v1 + (st.wHi 1 : ℝ) * v2) +
           (lane 16 13 sums : ℝ) * ((st.wLo 2 : ℝ) * v1 + (st.wHi 2 : ℝ) * v2) +
           (lane 16 14 sums : ℝ) * ((st.wLo 3 : ℝ) * v1 + (st.wHi 3 : ℝ) * v2) = _
    push_cast; ring
  have hsub1 : (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      (lane 16 0 sums : ℝ) * ((st.cLo : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x + (st.cHi : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x) -
      ∑ i : Fin 6, (lane 16 (1 + i.val) sums : ℝ) * ((st.uLo i : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x + (st.uHi i : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x)
    else 0) ≤
    (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      ((lane 16 0 sums * st.cLo : ℕ) : ℝ) * ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpLoU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) +
      ((lane 16 0 sums * st.cHi : ℕ) : ℝ) * ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpHiU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 + lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpLoL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 + lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpHiL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) := by
    split_ifs with h
    · obtain ⟨⟨hloL, hloU⟩, ⟨hhiL, hhiU⟩⟩ := htp_b n1 at_ dt h.1 h.2.1 h.2.2
      rw [hsum6 st.uLo]
      have h1 := mul_le_mul_of_nonneg_left hloU (Nat.cast_nonneg (α := ℝ) (lane 16 0 sums * st.cLo))
      have h2 := mul_le_mul_of_nonneg_left hhiU (Nat.cast_nonneg (α := ℝ) (lane 16 0 sums * st.cHi))
      have h3 := mul_le_mul_of_nonneg_left hloL (Nat.cast_nonneg (α := ℝ) (lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 + lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5))
      have h4 := mul_le_mul_of_nonneg_left hhiL (Nat.cast_nonneg (α := ℝ) (lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 + lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5))
      have hmul : (lane 16 0 sums : ℝ) * ((st.cLo : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x + (st.cHi : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x) =
          ((lane 16 0 sums * st.cLo : ℕ) : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
          ((lane 16 0 sums * st.cHi : ℕ) : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x := by push_cast; ring
      linarith
    · exact le_rfl
  have hsub2 : (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      -∑ i : Fin 6, (lane 16 (1 + i.val) sums : ℝ) * ((st.uLo i : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x + (st.uHi i : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x)
    else 0) ≤
    (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      -((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 + lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpLoL (n1 - 1) at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 + lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tpHiL (n1 - 1) at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) := by
    split_ifs with h
    · obtain ⟨⟨hloL, _⟩, ⟨hhiL, _⟩⟩ := htp_b (n1 - 1) at_ dt (by omega) h.2.2.1 h.2.2.2
      rw [hsum6 st.uLo]
      have h3 := mul_le_mul_of_nonneg_left hloL (Nat.cast_nonneg (α := ℝ) (lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 + lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5))
      have h4 := mul_le_mul_of_nonneg_left hhiL (Nat.cast_nonneg (α := ℝ) (lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 + lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5))
      linarith
    · exact le_rfl
  have hsub3 : (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
      ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x) -
      ∑ j : Fin 4, (lane 16 (7 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x)
    else 0) ≤
    (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
      ((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 + lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsLoU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) +
      ((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 + lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsHiU n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 + lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsLoL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) -
      ((lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 + lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsHiL n1 at_ dt) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) := by
    split_ifs with h
    · obtain ⟨⟨hloL, hloU⟩, ⟨hhiL, hhiU⟩⟩ := hts_b n1 at_ dt h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [hsum4_11, hsum4_7]
      have h1 := mul_le_mul_of_nonneg_left hloU (Nat.cast_nonneg (α := ℝ) (lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 + lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3))
      have h2 := mul_le_mul_of_nonneg_left hhiU (Nat.cast_nonneg (α := ℝ) (lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 + lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3))
      have h3 := mul_le_mul_of_nonneg_left hloL (Nat.cast_nonneg (α := ℝ) (lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 + lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3))
      have h4 := mul_le_mul_of_nonneg_left hhiL (Nat.cast_nonneg (α := ℝ) (lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 + lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3))
      linarith
    · exact le_rfl
  have hsub4 : (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
      ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x)
    else 0) ≤
    (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
      ((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 + lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsLoU n1 at_ (dt - 1)) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j)) +
      ((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 + lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (b.D + 1), ((lane 36 j (lookup3 b.tsHiU n1 at_ (dt - 1)) : ℝ) * ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ)) * (x ^ j * (1 - x) ^ (b.D - j))
     else 0) := by
    split_ifs with h
    · obtain ⟨⟨_, hloU⟩, ⟨_, hhiU⟩⟩ := hts_b n1 at_ (dt - 1) h.1 h.2.1 h.2.2.1 (by omega)
      rw [hsum4_11]
      have h1 := mul_le_mul_of_nonneg_left hloU (Nat.cast_nonneg (α := ℝ) (lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 + lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3))
      have h2 := mul_le_mul_of_nonneg_left hhiU (Nat.cast_nonneg (α := ℝ) (lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 + lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3))
      linarith
    · exact le_rfl
  have hmul_ite : ∀ (P : Prop) [Decidable P] (a b : ℝ), a * (if P then b else 0) = if P then a * b else 0 := by
    intro P _ a b; split_ifs <;> ring
  have hsum_ite6 : ∀ (P : Prop) [Decidable P] (F : Fin 6 → ℝ),
      ∑ i : Fin 6, (if P then F i else 0) = if P then ∑ i : Fin 6, F i else 0 := by
    intro P _ F; split_ifs <;> simp
  have hsum_ite4 : ∀ (P : Prop) [Decidable P] (F : Fin 4 → ℝ),
      ∑ i : Fin 4, (if P then F i else 0) = if P then ∑ i : Fin 4, F i else 0 := by
    intro P _ F; split_ifs <;> simp
  have hite_sub : ∀ (P : Prop) [Decidable P] (a b : ℝ),
      (if P then a else 0) - (if P then b else 0) = if P then a - b else 0 := by
    intro P _ a b; split_ifs <;> ring
  have hite_neg : ∀ (P : Prop) [Decidable P] (a : ℝ),
      -(if P then a else 0) = if P then -a else 0 := by
    intro P _ a; split_ifs <;> ring
  have hLHS :
    (lane 16 0 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
        (st.cLo : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x + (st.cHi : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x else 0) +
    ∑ r : Fin 6, (lane 16 (1 + r.val) sums : ℝ) *
      (-(if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo r : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x + (st.uHi r : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x else 0) -
       (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo r : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x + (st.uHi r : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x else 0)) +
    ∑ j : Fin 4, (lane 16 (7 + j.val) sums : ℝ) *
      (-(if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x else 0)) +
    ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) *
      ((if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
          (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x else 0) +
       (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x else 0)) =
    (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      (lane 16 0 sums : ℝ) * ((st.cLo : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x + (st.cHi : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x) -
      ∑ i : Fin 6, (lane 16 (1 + i.val) sums : ℝ) * ((st.uLo i : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x + (st.uHi i : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x)
    else 0) +
    (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      -∑ i : Fin 6, (lane 16 (1 + i.val) sums : ℝ) * ((st.uLo i : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x + (st.uHi i : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x)
    else 0) +
    (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
      ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x) -
      ∑ j : Fin 4, (lane 16 (7 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x)
    else 0) +
    (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
      ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) * ((st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x + (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x)
    else 0) := by
    simp only [mul_sub, mul_neg, mul_add, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, hmul_ite, hsum_ite6, hsum_ite4]
    rw [← hite_sub, ← hite_neg, ← hite_sub]; ring
  rw [hLHS]
  linarith [hsub1, hsub2, hsub3, hsub4]

/-! ### Part 4: Direct Master-Edge Flow Verification (`checkDirectFlow`, 0s `hedges`) -/

/-- Build a zero `BTree ℕ` of depth `d`. -/
def zeroBTree : ℕ → BTree ℕ
  | 0 => .leaf 0
  | d + 1 => let t := zeroBTree d; .node t t

theorem zeroBTree_wf (d : ℕ) : (zeroBTree d).WellFormed d := by
  induction d with
  | zero => exact trivial
  | succ d ih => exact ⟨ih, ih⟩

theorem zeroBTree_get (d i : ℕ) : (zeroBTree d).get d i = 0 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [zeroBTree, BTree.get]
    split_ifs <;> exact ih _

/-- 2-level bucket tree (`depth 8` outer × `depth 8` inner = 65,536 leaves). -/
def zeroBucketTree : BTree (BTree ℕ) :=
  let b0 := BTree.leaf (zeroBTree 8)
  let t1 := BTree.node b0 b0
  let t2 := BTree.node t1 t1
  let t3 := BTree.node t2 t2
  let t4 := BTree.node t3 t3
  let t5 := BTree.node t4 t4
  let t6 := BTree.node t5 t5
  let t7 := BTree.node t6 t6
  BTree.node t7 t7

theorem zeroBucketTree_wf : zeroBucketTree.WellFormed 8 := by
  refine ⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩

def constBTree {α : Type} (x : α) : ℕ → BTree α
  | 0 => .leaf x
  | d + 1 => let t := constBTree x d; .node t t

theorem constBTree_get {α : Type} (x : α) (d i : ℕ) : (constBTree x d).get d i = x := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [constBTree, BTree.get]; split_ifs <;> exact ih _

theorem zeroBucketTree_get (b : ℕ) : zeroBucketTree.get 8 b = zeroBTree 8 :=
  constBTree_get (zeroBTree 8) 8 b

def btreeModify {α : Type} : ℕ → BTree α → ℕ → (α → α) → BTree α
  | 0, .leaf v, _, f => .leaf (f v)
  | d + 1, .node l r, i, f =>
    if i &&& 1 == 0 then .node (btreeModify d l (i >>> 1) f) r
    else .node l (btreeModify d r (i >>> 1) f)
  | _, t, _, _ => t

theorem btreeModify_wf {α : Type} {d : ℕ} {t : BTree α} (ht : t.WellFormed d)
    (i : ℕ) (f : α → α) : (btreeModify d t i f).WellFormed d := by
  induction d generalizing t i with
  | zero => cases t with | leaf _ => exact trivial | node _ _ => exact ht
  | succ d ih =>
    cases t with
    | leaf _ => exact ht
    | node l r =>
      unfold btreeModify; split_ifs
      · exact ⟨ih ht.1 _ , ht.2⟩
      · exact ⟨ht.1, ih ht.2 _⟩

theorem btreeModify_get {α : Type} {d : ℕ} {t : BTree α} (ht : t.WellFormed d)
    (i j : ℕ) (hi : i < 2 ^ d) (hj : j < 2 ^ d) (f : α → α) :
    (btreeModify d t i f).get d j = if j = i then f (t.get d j) else t.get d j := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf v =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; rfl
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      have hi' : i >>> 1 < 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at hi; omega
      have hj' : j >>> 1 < 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at hj; omega
      have hbit : ∀ x : ℕ, (x &&& 1 == 0) = decide (x % 2 = 0) := by
        intro x; change (x &&& (2 ^ 1 - 1) == 0) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; rfl
      have hdiv : ∀ x : ℕ, x >>> 1 = x / 2 := fun x => Nat.shiftRight_eq_div_pow x 1
      unfold btreeModify
      by_cases hbi : (i &&& 1 == 0) = true <;> by_cases hbj : (j &&& 1 == 0) = true
      · simp only [hbi, hbj, ↓reduceIte, BTree.get]
        rw [ih ht.1 _ _ hi' hj']
        rw [hbit] at hbi hbj; simp only [decide_eq_true_eq] at hbi hbj
        rw [hdiv, hdiv]
        split_ifs <;> first | rfl | omega
      · simp only [hbi, hbj, ↓reduceIte, Bool.false_eq_true, BTree.get]
        rw [hbit] at hbi hbj; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hbi hbj
        rw [if_neg (by omega)]
      · simp only [hbi, hbj, ↓reduceIte, Bool.false_eq_true, BTree.get]
        rw [hbit] at hbi hbj; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hbi hbj
        rw [if_neg (by omega)]
      · simp only [hbi, hbj, ↓reduceIte, Bool.false_eq_true, BTree.get]
        rw [ih ht.2 _ _ hi' hj']
        rw [hbit] at hbi hbj; simp only [decide_eq_true_eq] at hbi hbj
        rw [hdiv, hdiv]
        split_ifs <;> first | rfl | omega

/-- Accumulate sparse edge flow weights into `(outBucket, inBucket, sumW)` for one block
`(bU, bV, n, uv, _)` aligned with `(mask, weights)`, checking `((sw + w) &&& gMask == 0)`
at each non-zero edge so forward no-carry holds inductively. -/
def accumBlockFlow (gMask : ℕ) : ℕ → ℕ → ℕ → List ℕ → BTree ℕ → BTree ℕ → ℕ →
    Option (BTree ℕ × BTree ℕ × ℕ)
  | 0, _, _, ws, ob, ib, sw =>
    if ws.isEmpty then some (ob, ib, sw) else none
  | n + 1, uv, mask, ws, ob, ib, sw =>
    if (mask &&& 1) == 0 then
      accumBlockFlow gMask n (uv >>> 16) (mask >>> 1) ws ob ib sw
    else
      match ws with
      | [] => none
      | w :: ws' =>
        let sw' := sw + w
        if sw' &&& gMask == 0 then
          let loU := uv &&& 0xFF
          let loV := (uv >>> 8) &&& 0xFF
          accumBlockFlow gMask n (uv >>> 16) (mask >>> 1) ws'
            (ob.addAt 8 loU w) (ib.addAt 8 loV w) sw'
        else none

/-- Walk `masterRaw` and `flowRaw` in lockstep, accumulating `outTree`, `inTree`, and total
edge flow `sumW` across all blocks. -/
def accumMasterFlow (gMask : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × List ℕ) →
    BTree (BTree ℕ) → BTree (BTree ℕ) → ℕ → Option (BTree (BTree ℕ) × BTree (BTree ℕ) × ℕ)
  | [], [], ot, it, sw => some (ot, it, sw)
  | (bU, bV, n, uv, _) :: rs, (mask, ws) :: fs, ot, it, sw =>
    if mask == 0 && ws.isEmpty then
      accumMasterFlow gMask rs fs ot it sw
    else
      let ob0 := ot.get 8 bU
      let ib0 := it.get 8 bV
      match accumBlockFlow gMask n uv mask ws ob0 ib0 sw with
      | none => none
      | some (ob1, ib1, sw1) =>
        let ot1 := btreeModify 8 ot bU (fun _ => ob1)
        let it1 := btreeModify 8 it bV (fun _ => ib1)
        accumMasterFlow gMask rs fs ot1 it1 sw1
  | _, _, _, _, _ => none

/-- Check `swarLe 64 M (sPlus[v] + inFlow[v]) (sMinus[v] + outFlow[v])` for all orbits `v`
in bucket `b` (`256 * b + lo`, skipping `v = 0`). -/
def checkBucketBalance (M : ℕ) (b : ℕ) (spB smB ob ib : BTree ℕ) : ℕ → Bool
  | 0 => true
  | lo + 1 =>
    let ok :=
      if b == 0 && lo == 0 then true
      else
        let sp := spB.get 8 lo
        let sm := smB.get 8 lo
        let outW := ob.get 8 lo
        let inW := ib.get 8 lo
        swarLe 64 M (sp + inW) (sm + outW)
    ok && checkBucketBalance M b spB smB ob ib lo

def checkAllBucketsBalance (M : ℕ) (spT smT outT inT : BTree (BTree ℕ)) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    checkBucketBalance M b (spT.get 8 b) (smT.get 8 b) (outT.get 8 b) (inT.get 8 b) 256 &&
    checkAllBucketsBalance M spT smT outT inT b

def checkBucketDemandsBound (M : ℕ) (gMask lim : ℕ) (spB smB : BTree ℕ) : ℕ → Bool
  | 0 => true
  | lo + 1 =>
    let sp := spB.get 8 lo
    let sm := smB.get 8 lo
    (sp < lim) && (sp &&& gMask == 0) &&
    (sm < lim) && (sm &&& gMask == 0) &&
    checkBucketDemandsBound M gMask lim spB smB lo

def checkAllDemandsBound (M : ℕ) (spT smT : BTree (BTree ℕ)) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let gMask := guardMask 54 10 M
    let lim := 1 <<< (64 * M)
    checkBucketDemandsBound M gMask lim (spT.get 8 b) (smT.get 8 b) 256 &&
    checkAllDemandsBound M spT smT b

def checkFlowWeightsBound (M : ℕ) (flowRaw : List (ℕ × List ℕ)) : Bool :=
  let gMask := guardMask 54 10 M
  let lim := 1 <<< (64 * M)
  flowRaw.all fun blk => blk.2.all fun w => (w < lim) && (w &&& gMask == 0)

/-- Complete direct flow verifier for one step (`M` modes, 64-bit lanes, 0s `hedges`). -/
def checkDirectFlow (M : ℕ) (spT smT : BTree (BTree ℕ))
    (masterRaw : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (flowRaw : List (ℕ × List ℕ)) : Bool :=
  let gMask := guardMask 54 10 M
  checkAllDemandsBound M spT smT 202 &&
  checkFlowWeightsBound M flowRaw &&
  match accumMasterFlow gMask masterRaw flowRaw zeroBucketTree zeroBucketTree 0 with
  | none => false
  | some (outT, inT, _) =>
    checkAllBucketsBalance M spT smT outT inT 202

/-- Extract orbit `v = 256 * b + lo` from a 2-level `BTree (BTree ℕ)`. -/
def get2L (t : BTree (BTree ℕ)) (v : ℕ) : ℕ :=
  (t.get 8 (v / 256)).get 8 (v % 256)

/-- Forward invariant for `accumBlockFlow` (zero `sorry`). -/
private theorem accumBlockFlow_inv {M j : ℕ} (hj : j < M)
    {f : ℕ → ℝ} {bU bV : ℕ}
    {n uv mask : ℕ} {ws : List ℕ} {ob0 ib0 ob1 ib1 : BTree ℕ} {sw0 sw1 : ℕ}
    (hob0 : ob0.WellFormed 8) (hib0 : ib0.WellFormed 8)
    (hsw0_lt : sw0 < 2 ^ (64 * M)) (hsw0_lane : ∀ m < M, lane 64 m sw0 < 2 ^ 54)
    (ho0 : ∀ lo < 256, ob0.get 8 lo < 2 ^ (64 * M) ∧ ∀ m < M, lane 64 m (ob0.get 8 lo) ≤ lane 64 m sw0)
    (hi0 : ∀ lo < 256, ib0.get 8 lo < 2 ^ (64 * M) ∧ ∀ m < M, lane 64 m (ib0.get 8 lo) ≤ lane 64 m sw0)
    (hedge : ∀ e ∈ unpackUVs n uv, f (256 * bU + e.1) ≤ f (256 * bV + e.2))
    (hws : ∀ w ∈ ws, w < 2 ^ (64 * M) ∧ w &&& guardMask 54 10 M = 0)
    (hacc : accumBlockFlow (guardMask 54 10 M) n uv mask ws ob0 ib0 sw0 = some (ob1, ib1, sw1)) :
    ob1.WellFormed 8 ∧ ib1.WellFormed 8 ∧
    sw1 < 2 ^ (64 * M) ∧ (∀ m < M, lane 64 m sw1 < 2 ^ 54) ∧ (∀ m < M, lane 64 m sw0 ≤ lane 64 m sw1) ∧
    (∀ lo < 256, ob1.get 8 lo < 2 ^ (64 * M) ∧ ∀ m < M, lane 64 m (ob1.get 8 lo) ≤ lane 64 m sw1) ∧
    (∀ lo < 256, ib1.get 8 lo < 2 ^ (64 * M) ∧ ∀ m < M, lane 64 m (ib1.get 8 lo) ≤ lane 64 m sw1) ∧
    (∑ lo ∈ Finset.range 256, f (256 * bU + lo) * ((lane 64 j (ob1.get 8 lo) : ℝ) - (lane 64 j (ob0.get 8 lo) : ℝ))) -
    (∑ lo ∈ Finset.range 256, f (256 * bV + lo) * ((lane 64 j (ib1.get 8 lo) : ℝ) - (lane 64 j (ib0.get 8 lo) : ℝ))) ≤ 0 := by
  induction n generalizing uv mask ws ob0 ib0 sw0 with
  | zero =>
    unfold accumBlockFlow at hacc
    split_ifs at hacc with hemp
    · injection hacc with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
      exact ⟨hob0, hib0, hsw0_lt, hsw0_lane, fun _ _ => le_rfl, ho0, hi0, by simp⟩
  | succ n ih =>
    unfold accumBlockFlow at hacc
    split_ifs at hacc with hbit
    · exact ih hob0 hib0 hsw0_lt hsw0_lane ho0 hi0
        (fun e he => hedge e (List.mem_cons_of_mem _ he)) hws hacc
    · cases ws with
      | nil => cases hacc
      | cons w ws' =>
        dsimp only at hacc
        split_ifs at hacc with hgm
        · simp only [beq_iff_eq] at hgm
          set loU := uv &&& 0xFF
          set loV := (uv >>> 8) &&& 0xFF
          have hloU : loU < 256 := by
            change uv &&& (2 ^ 8 - 1) < 2 ^ 8
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          have hloV : loV < 256 := by
            change (uv >>> 8) &&& (2 ^ 8 - 1) < 2 ^ 8
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          have hw_b := hws w List.mem_cons_self
          have hw_lane : ∀ m < M, lane 64 m w < 2 ^ 54 := fun m hm =>
            lane_lt_of_guardMask (W := 54) (G := 10) hw_b.2 hm
          have hsw_no : ∀ m < M, lane 64 m sw0 + lane 64 m w < 2 ^ 64 := fun m hm => by
            have h1 := hsw0_lane m hm; have h2 := hw_lane m hm; omega
          obtain ⟨hsw'_lt, hsw'_add⟩ := lane_add_no_carry hsw0_lt hw_b.1 hsw_no
          have hsw'_lane : ∀ m < M, lane 64 m (sw0 + w) < 2 ^ 54 := fun m hm =>
            lane_lt_of_guardMask (W := 54) (G := 10) hgm hm
          have ho' : ∀ lo < 256, (ob0.addAt 8 loU w).get 8 lo < 2 ^ (64 * M) ∧
              ∀ m < M, lane 64 m ((ob0.addAt 8 loU w).get 8 lo) ≤ lane 64 m (sw0 + w) := by
            intro lo hlo
            rw [BTree.get_addAt hob0 loU lo w, Nat.mod_eq_of_lt (show lo < 2 ^ 8 by omega), Nat.mod_eq_of_lt (show loU < 2 ^ 8 by omega)]
            split_ifs with heq
            · have hno : ∀ m < M, lane 64 m (ob0.get 8 lo) + lane 64 m w < 2 ^ 64 := fun m hm => by
                have h1 := (ho0 lo hlo).2 m hm; have h2 := hsw0_lane m hm; have h3 := hw_lane m hm; omega
              obtain ⟨hlt, hladd⟩ := lane_add_no_carry (ho0 lo hlo).1 hw_b.1 hno
              refine ⟨hlt, fun m hm => ?_⟩
              rw [hladd m hm, hsw'_add m hm]; exact Nat.add_le_add_right ((ho0 lo hlo).2 m hm) _
            · refine ⟨(ho0 lo hlo).1, fun m hm => ?_⟩
              rw [hsw'_add m hm]; exact le_trans ((ho0 lo hlo).2 m hm) (Nat.le_add_right _ _)
          have hi' : ∀ lo < 256, (ib0.addAt 8 loV w).get 8 lo < 2 ^ (64 * M) ∧
              ∀ m < M, lane 64 m ((ib0.addAt 8 loV w).get 8 lo) ≤ lane 64 m (sw0 + w) := by
            intro lo hlo
            rw [BTree.get_addAt hib0 loV lo w, Nat.mod_eq_of_lt (show lo < 2 ^ 8 by omega), Nat.mod_eq_of_lt (show loV < 2 ^ 8 by omega)]
            split_ifs with heq
            · have hno : ∀ m < M, lane 64 m (ib0.get 8 lo) + lane 64 m w < 2 ^ 64 := fun m hm => by
                have h1 := (hi0 lo hlo).2 m hm; have h2 := hsw0_lane m hm; have h3 := hw_lane m hm; omega
              obtain ⟨hlt, hladd⟩ := lane_add_no_carry (hi0 lo hlo).1 hw_b.1 hno
              refine ⟨hlt, fun m hm => ?_⟩
              rw [hladd m hm, hsw'_add m hm]; exact Nat.add_le_add_right ((hi0 lo hlo).2 m hm) _
            · refine ⟨(hi0 lo hlo).1, fun m hm => ?_⟩
              rw [hsw'_add m hm]; exact le_trans ((hi0 lo hlo).2 m hm) (Nat.le_add_right _ _)
          obtain ⟨hob1_wf, hib1_wf, hsw1_lt, hsw1_lane, hsw1_ge, ho1, hi1, hpot_rest⟩ :=
            ih (BTree.wellFormed_addAt hob0 loU w) (BTree.wellFormed_addAt hib0 loV w)
              hsw'_lt hsw'_lane ho' hi'
              (fun e he => hedge e (List.mem_cons_of_mem _ he))
              (fun x hx => hws x (List.mem_cons_of_mem _ hx)) hacc
          -- Compute the one-edge change in potential: `(f(u) - f(v)) * lane 64 j w ≤ 0`
          have hstep_o : ∑ lo ∈ Finset.range 256,
              f (256 * bU + lo) * ((lane 64 j ((ob0.addAt 8 loU w).get 8 lo) : ℝ) - (lane 64 j (ob0.get 8 lo) : ℝ)) =
              f (256 * bU + loU) * (lane 64 j w : ℝ) := by
            rw [Finset.sum_eq_single loU]
            · rw [BTree.get_addAt hob0 loU loU w, if_pos rfl]
              have hno : ∀ m < M, lane 64 m (ob0.get 8 loU) + lane 64 m w < 2 ^ 64 := fun m hm => by
                have h1 := (ho0 loU hloU).2 m hm; have h2 := hsw0_lane m hm; have h3 := hw_lane m hm; omega
              rw [(lane_add_no_carry (ho0 loU hloU).1 hw_b.1 hno).2 j hj]; push_cast; ring
            · intro lo hlo hne
              rw [BTree.get_addAt hob0 loU lo w, Nat.mod_eq_of_lt (show lo < 2 ^ 8 by have := Finset.mem_range.mp hlo; omega), Nat.mod_eq_of_lt (show loU < 2 ^ 8 by omega), if_neg hne]; ring
            · intro hnot; exact (hnot (Finset.mem_range.mpr hloU)).elim
          have hstep_i : ∑ lo ∈ Finset.range 256,
              f (256 * bV + lo) * ((lane 64 j ((ib0.addAt 8 loV w).get 8 lo) : ℝ) - (lane 64 j (ib0.get 8 lo) : ℝ)) =
              f (256 * bV + loV) * (lane 64 j w : ℝ) := by
            rw [Finset.sum_eq_single loV]
            · rw [BTree.get_addAt hib0 loV loV w, if_pos rfl]
              have hno : ∀ m < M, lane 64 m (ib0.get 8 loV) + lane 64 m w < 2 ^ 64 := fun m hm => by
                have h1 := (hi0 loV hloV).2 m hm; have h2 := hsw0_lane m hm; have h3 := hw_lane m hm; omega
              rw [(lane_add_no_carry (hi0 loV hloV).1 hw_b.1 hno).2 j hj]; push_cast; ring
            · intro lo hlo hne
              rw [BTree.get_addAt hib0 loV lo w, Nat.mod_eq_of_lt (show lo < 2 ^ 8 by have := Finset.mem_range.mp hlo; omega), Nat.mod_eq_of_lt (show loV < 2 ^ 8 by omega), if_neg hne]; ring
            · intro hnot; exact (hnot (Finset.mem_range.mpr hloV)).elim
          have htel_o : ∑ lo ∈ Finset.range 256, f (256 * bU + lo) * ((lane 64 j (ob1.get 8 lo) : ℝ) - (lane 64 j (ob0.get 8 lo) : ℝ)) =
              (∑ lo ∈ Finset.range 256, f (256 * bU + lo) * ((lane 64 j (ob1.get 8 lo) : ℝ) - (lane 64 j ((ob0.addAt 8 loU w).get 8 lo) : ℝ))) +
              f (256 * bU + loU) * (lane 64 j w : ℝ) := by
            rw [← hstep_o, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro lo _; ring
          have htel_i : ∑ lo ∈ Finset.range 256, f (256 * bV + lo) * ((lane 64 j (ib1.get 8 lo) : ℝ) - (lane 64 j (ib0.get 8 lo) : ℝ)) =
              (∑ lo ∈ Finset.range 256, f (256 * bV + lo) * ((lane 64 j (ib1.get 8 lo) : ℝ) - (lane 64 j ((ib0.addAt 8 loV w).get 8 lo) : ℝ))) +
              f (256 * bV + loV) * (lane 64 j w : ℝ) := by
            rw [← hstep_i, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro lo _; ring
          have hedge0 : f (256 * bU + loU) ≤ f (256 * bV + loV) := hedge (loU, loV) List.mem_cons_self
          have hw_nn : (0 : ℝ) ≤ (lane 64 j w : ℝ) := Nat.cast_nonneg _
          have hdiff0 : f (256 * bU + loU) * (lane 64 j w : ℝ) - f (256 * bV + loV) * (lane 64 j w : ℝ) ≤ 0 := by
            have := mul_le_mul_of_nonneg_right hedge0 hw_nn; linarith
          refine ⟨hob1_wf, hib1_wf, hsw1_lt, hsw1_lane, fun m hm => ?_, ho1, hi1, ?_⟩
          · calc lane 64 m sw0 ≤ lane 64 m sw0 + lane 64 m w := Nat.le_add_right _ _
              _ = lane 64 m (sw0 + w) := (hsw'_add m hm).symm
              _ ≤ lane 64 m sw1 := hsw1_ge m hm
          · rw [htel_o, htel_i]
            have hadd_sub : ∀ (a b c d : ℝ), a - c ≤ 0 → b - d ≤ 0 → (a + b) - (c + d) ≤ 0 := fun a b c d h1 h2 => by linarith
            exact hadd_sub _ _ _ _ hpot_rest hdiff0

/-- Forward invariant for `accumMasterFlow` (zero `sorry`). -/
private theorem accumMasterFlow_inv {M j : ℕ} (hj : j < M)
    {f : ℕ → ℝ}
    {masterRaw : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {flowRaw : List (ℕ × List ℕ)}
    {ot0 it0 ot1 it1 : BTree (BTree ℕ)} {sw0 sw1 : ℕ}
    (hot0 : ot0.WellFormed 8) (hit0 : it0.WellFormed 8)
    (hot0_in : ∀ b < 202, (ot0.get 8 b).WellFormed 8)
    (hit0_in : ∀ b < 202, (it0.get 8 b).WellFormed 8)
    (hsw0_lt : sw0 < 2 ^ (64 * M)) (hsw0_lane : ∀ m < M, lane 64 m sw0 < 2 ^ 54)
    (ho0 : ∀ b < 202, ∀ lo < 256, (ot0.get 8 b).get 8 lo < 2 ^ (64 * M) ∧
      ∀ m < M, lane 64 m ((ot0.get 8 b).get 8 lo) ≤ lane 64 m sw0)
    (hi0 : ∀ b < 202, ∀ lo < 256, (it0.get 8 b).get 8 lo < 2 ^ (64 * M) ∧
      ∀ m < M, lane 64 m ((it0.get 8 b).get 8 lo) ≤ lane 64 m sw0)
    (hblocks_lt : ∀ r ∈ masterRaw, r.1 < 202 ∧ r.2.1 < 202)
    (hedges : ∀ blk ∈ unpackMasterBlocks masterRaw, ∀ e ∈ blk.2.2,
      f (256 * blk.1 + e.1) ≤ f (256 * blk.2.1 + e.2))
    (hfw : ∀ blk ∈ flowRaw, ∀ w ∈ blk.2, w < 2 ^ (64 * M) ∧ w &&& guardMask 54 10 M = 0)
    (hacc : accumMasterFlow (guardMask 54 10 M) masterRaw flowRaw ot0 it0 sw0 = some (ot1, it1, sw1)) :
    (∀ b < 202, ∀ lo < 256, (ot1.get 8 b).get 8 lo < 2 ^ (64 * M) ∧
      ∀ m < M, lane 64 m ((ot1.get 8 b).get 8 lo) < 2 ^ 54) ∧
    (∀ b < 202, ∀ lo < 256, (it1.get 8 b).get 8 lo < 2 ^ (64 * M) ∧
      ∀ m < M, lane 64 m ((it1.get 8 b).get 8 lo) < 2 ^ 54) ∧
    (∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
      f (256 * b + lo) * (((lane 64 j ((ot1.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((ot0.get 8 b).get 8 lo) : ℝ)) -
                          ((lane 64 j ((it1.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((it0.get 8 b).get 8 lo) : ℝ)))) ≤ 0 := by
  induction masterRaw generalizing flowRaw ot0 it0 sw0 with
  | nil =>
    cases flowRaw with
    | nil =>
      unfold accumMasterFlow at hacc
      injection hacc with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
      refine ⟨fun b hb lo hlo => ⟨(ho0 b hb lo hlo).1, fun m hm => lt_of_le_of_lt ((ho0 b hb lo hlo).2 m hm) (hsw0_lane m hm)⟩,
              fun b hb lo hlo => ⟨(hi0 b hb lo hlo).1, fun m hm => lt_of_le_of_lt ((hi0 b hb lo hlo).2 m hm) (hsw0_lane m hm)⟩,
              by simp⟩
    | cons _ _ => cases hacc
  | cons r rs ih =>
    cases flowRaw with
    | nil => cases hacc
    | cons fl fs =>
      rcases r with ⟨bU, bV, n, uv, perm⟩
      rcases fl with ⟨mask, ws⟩
      have hbU : bU < 202 := (hblocks_lt _ List.mem_cons_self).1
      have hbV : bV < 202 := (hblocks_lt _ List.mem_cons_self).2
      have hblocks_lt' := fun x hx => hblocks_lt x (List.mem_cons_of_mem _ hx)
      have hedges0 : ∀ e ∈ unpackUVs n uv, f (256 * bU + e.1) ≤ f (256 * bV + e.2) :=
        hedges (bU, bV, unpackUVs n uv) List.mem_cons_self
      have hedges' : ∀ blk ∈ unpackMasterBlocks rs, ∀ e ∈ blk.2.2,
          f (256 * blk.1 + e.1) ≤ f (256 * blk.2.1 + e.2) :=
        fun blk hblk => hedges blk (List.mem_cons_of_mem _ hblk)
      have hws0 := hfw (mask, ws) List.mem_cons_self
      have hfw' := fun x hx => hfw x (List.mem_cons_of_mem _ hx)
      unfold accumMasterFlow at hacc
      split_ifs at hacc with hskip
      · exact ih hot0 hit0 hot0_in hit0_in hsw0_lt hsw0_lane ho0 hi0 hblocks_lt' hedges' hfw' hacc
      · cases hblk : accumBlockFlow (guardMask 54 10 M) n uv mask ws (ot0.get 8 bU) (it0.get 8 bV) sw0 with
        | none => dsimp only at hacc; rw [hblk] at hacc; cases hacc
        | some triple =>
          rcases triple with ⟨ob1, ib1, sw'⟩
          dsimp only at hacc; rw [hblk] at hacc
          obtain ⟨hob1_wf, hib1_wf, hsw'_lt, hsw'_lane, hsw'_ge, ho_blk, hi_blk, hpot_blk⟩ :=
            accumBlockFlow_inv hj (hot0_in bU hbU) (hit0_in bV hbV) hsw0_lt hsw0_lane
              (ho0 bU hbU) (hi0 bV hbV) hedges0 hws0 hblk
          set ot' := btreeModify 8 ot0 bU (fun _ => ob1)
          set it' := btreeModify 8 it0 bV (fun _ => ib1)
          have hot'_wf : ot'.WellFormed 8 := btreeModify_wf hot0 bU _
          have hit'_wf : it'.WellFormed 8 := btreeModify_wf hit0 bV _
          have hot'_get : ∀ b < 202, ot'.get 8 b = if b = bU then ob1 else ot0.get 8 b := fun b hb =>
            btreeModify_get hot0 bU b (by omega) (by omega) _
          have hit'_get : ∀ b < 202, it'.get 8 b = if b = bV then ib1 else it0.get 8 b := fun b hb =>
            btreeModify_get hit0 bV b (by omega) (by omega) _
          have hot'_in : ∀ b < 202, (ot'.get 8 b).WellFormed 8 := fun b hb => by
            dsimp only [ot'] at hot'_get ⊢; rw [hot'_get b hb]; split_ifs
            · exact hob1_wf
            · exact hot0_in b hb
          have hit'_in : ∀ b < 202, (it'.get 8 b).WellFormed 8 := fun b hb => by
            dsimp only [it'] at hit'_get ⊢; rw [hit'_get b hb]; split_ifs
            · exact hib1_wf
            · exact hit0_in b hb
          have ho' : ∀ b < 202, ∀ lo < 256, (ot'.get 8 b).get 8 lo < 2 ^ (64 * M) ∧
              ∀ m < M, lane 64 m ((ot'.get 8 b).get 8 lo) ≤ lane 64 m sw' := fun b hb lo hlo => by
            rw [hot'_get b hb]; split_ifs
            · exact ho_blk lo hlo
            · exact ⟨(ho0 b hb lo hlo).1, fun m hm => le_trans ((ho0 b hb lo hlo).2 m hm) (hsw'_ge m hm)⟩
          have hi' : ∀ b < 202, ∀ lo < 256, (it'.get 8 b).get 8 lo < 2 ^ (64 * M) ∧
              ∀ m < M, lane 64 m ((it'.get 8 b).get 8 lo) ≤ lane 64 m sw' := fun b hb lo hlo => by
            rw [hit'_get b hb]; split_ifs
            · exact hi_blk lo hlo
            · exact ⟨(hi0 b hb lo hlo).1, fun m hm => le_trans ((hi0 b hb lo hlo).2 m hm) (hsw'_ge m hm)⟩
          obtain ⟨ho1, hi1, hpot_rest⟩ :=
            ih hot'_wf hit'_wf hot'_in hit'_in hsw'_lt hsw'_lane ho' hi' hblocks_lt' hedges' hfw' hacc
          refine ⟨ho1, hi1, ?_⟩
          have hstep_o : ∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
              f (256 * b + lo) * ((lane 64 j ((ot'.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((ot0.get 8 b).get 8 lo) : ℝ)) =
              ∑ lo ∈ Finset.range 256, f (256 * bU + lo) * ((lane 64 j (ob1.get 8 lo) : ℝ) - (lane 64 j ((ot0.get 8 bU).get 8 lo) : ℝ)) := by
            rw [Finset.sum_eq_single bU]
            · rw [hot'_get bU hbU, if_pos rfl]
            · intro b hb hne; rw [hot'_get b (Finset.mem_range.mp hb), if_neg hne]; simp
            · intro hnot; exact (hnot (Finset.mem_range.mpr hbU)).elim
          have hstep_i : ∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
              f (256 * b + lo) * ((lane 64 j ((it'.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((it0.get 8 b).get 8 lo) : ℝ)) =
              ∑ lo ∈ Finset.range 256, f (256 * bV + lo) * ((lane 64 j (ib1.get 8 lo) : ℝ) - (lane 64 j ((it0.get 8 bV).get 8 lo) : ℝ)) := by
            rw [Finset.sum_eq_single bV]
            · rw [hit'_get bV hbV, if_pos rfl]
            · intro b hb hne; rw [hit'_get b (Finset.mem_range.mp hb), if_neg hne]; simp
            · intro hnot; exact (hnot (Finset.mem_range.mpr hbV)).elim
          have hsplit : ∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
              f (256 * b + lo) * (((lane 64 j ((ot1.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((ot0.get 8 b).get 8 lo) : ℝ)) -
                                  ((lane 64 j ((it1.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((it0.get 8 b).get 8 lo) : ℝ))) =
              (∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
                f (256 * b + lo) * (((lane 64 j ((ot1.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((ot'.get 8 b).get 8 lo) : ℝ)) -
                                    ((lane 64 j ((it1.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((it'.get 8 b).get 8 lo) : ℝ)))) +
              ((∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
                f (256 * b + lo) * ((lane 64 j ((ot'.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((ot0.get 8 b).get 8 lo) : ℝ))) -
               (∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
                f (256 * b + lo) * ((lane 64 j ((it'.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((it0.get 8 b).get 8 lo) : ℝ)))) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro lo _; ring
          rw [hsplit, hstep_o, hstep_i]; linarith

/-- Soundness of `checkDirectFlow`: given `masterRaw` whose unpacked edges are all valid poset
edges (such as `masterRawAll_valid`), proves that for every `g ≥ 0` with `g(bot) = 0` and
every mode `j < M`, the scaled demand sum `∑ v, f(v) * (sPlus[v, j] - sMinus[v, j]) ≤ 0`. -/
theorem directFlow_nonpos {M : ℕ} {spT smT : BTree (BTree ℕ)}
    {masterRaw : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {flowRaw : List (ℕ × List ℕ)}
    (hblocks_lt : ∀ r ∈ masterRaw, r.1 < 202 ∧ r.2.1 < 202)
    (hedges : ∀ blk ∈ unpackMasterBlocks masterRaw, ∀ e ∈ blk.2.2,
      ∀ (g : TileCfg 4 5 → ℝ), (∀ τ, 0 ≤ g τ) →
        orbitVal 4 5 g (BTree.get 16 orbCodeTree (256 * blk.1 + e.1)) ≤
        orbitVal 4 5 g (BTree.get 16 orbCodeTree (256 * blk.2.1 + e.2)))
    (hchk : checkDirectFlow M spT smT masterRaw flowRaw = true)
    {g : TileCfg 4 5 → ℝ} (hg0 : ∀ τ, 0 ≤ g τ)
    (hgbot : orbitVal 4 5 g (BTree.get 16 orbCodeTree 0) = 0)
    {j : ℕ} (hj : j < M) :
    ∑ v ∈ Finset.range (202 * 256),
      orbitVal 4 5 g (BTree.get 16 orbCodeTree v) *
        ((lane 64 j (get2L spT v) : ℝ) - (lane 64 j (get2L smT v) : ℝ)) ≤ 0 := by
  unfold checkDirectFlow at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hdem, hfw⟩, hacc⟩ := hchk
  cases hres : accumMasterFlow (guardMask 54 10 M) masterRaw flowRaw zeroBucketTree zeroBucketTree 0 with
  | none => rw [hres] at hacc; simp at hacc
  | some triple =>
    rcases triple with ⟨outT, inT, sumW⟩
    rw [hres] at hacc
    have hlim_eq : (1 <<< (64 * M)) = 2 ^ (64 * M) := by simp [Nat.shiftLeft_eq]
    -- Extract demand bounds
    have hdem_b : ∀ b < 202, ∀ lo < 256,
        (spT.get 8 b).get 8 lo < 2 ^ (64 * M) ∧ (spT.get 8 b).get 8 lo &&& guardMask 54 10 M = 0 ∧
        (smT.get 8 b).get 8 lo < 2 ^ (64 * M) ∧ (smT.get 8 b).get 8 lo &&& guardMask 54 10 M = 0 := by
      have h1 : ∀ k, checkAllDemandsBound M spT smT k = true →
          ∀ b < k, ∀ lo < 256,
            (spT.get 8 b).get 8 lo < 2 ^ (64 * M) ∧ (spT.get 8 b).get 8 lo &&& guardMask 54 10 M = 0 ∧
            (smT.get 8 b).get 8 lo < 2 ^ (64 * M) ∧ (smT.get 8 b).get 8 lo &&& guardMask 54 10 M = 0 := by
        intro k; induction k with
        | zero => intro _ b hb; omega
        | succ k ih =>
          intro h b hb lo hlo
          unfold checkAllDemandsBound at h; simp only [Bool.and_eq_true] at h
          by_cases he : b = k
          · subst he
            have h2 : ∀ l, checkBucketDemandsBound M (guardMask 54 10 M) (1 <<< (64 * M)) (spT.get 8 b) (smT.get 8 b) l = true →
                ∀ x < l, (spT.get 8 b).get 8 x < 2 ^ (64 * M) ∧ (spT.get 8 b).get 8 x &&& guardMask 54 10 M = 0 ∧
                         (smT.get 8 b).get 8 x < 2 ^ (64 * M) ∧ (smT.get 8 b).get 8 x &&& guardMask 54 10 M = 0 := by
              intro l; induction l with
              | zero => intro _ x hx; omega
              | succ l ihl =>
                intro hl x hx
                unfold checkBucketDemandsBound at hl
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
                by_cases hx' : x = l
                · subst hx'; rw [hlim_eq] at hl; exact ⟨hl.1.1.1.1, hl.1.1.1.2, hl.1.1.2, hl.1.2⟩
                · exact ihl hl.2 x (by omega)
            exact h2 256 h.1 lo hlo
          · exact ih h.2 b (by omega) lo hlo
      exact h1 202 hdem
    -- Extract flow weight bounds
    have hfw_b : ∀ blk ∈ flowRaw, ∀ w ∈ blk.2, w < 2 ^ (64 * M) ∧ w &&& guardMask 54 10 M = 0 := by
      unfold checkFlowWeightsBound at hfw
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hlim_eq] at hfw
      exact hfw
    -- Extract balance inequalities
    have hbal_b : ∀ b < 202, ∀ lo < 256, ¬ (b = 0 ∧ lo = 0) →
        swarLe 64 M ((spT.get 8 b).get 8 lo + (inT.get 8 b).get 8 lo)
                    ((smT.get 8 b).get 8 lo + (outT.get 8 b).get 8 lo) = true := by
      have h1 : ∀ k, checkAllBucketsBalance M spT smT outT inT k = true →
          ∀ b < k, ∀ lo < 256, ¬ (b = 0 ∧ lo = 0) →
            swarLe 64 M ((spT.get 8 b).get 8 lo + (inT.get 8 b).get 8 lo)
                        ((smT.get 8 b).get 8 lo + (outT.get 8 b).get 8 lo) = true := by
        intro k; induction k with
        | zero => intro _ b hb; omega
        | succ k ih =>
          intro h b hb lo hlo hnz
          unfold checkAllBucketsBalance at h; simp only [Bool.and_eq_true] at h
          by_cases he : b = k
          · subst he
            have h2 : ∀ l, checkBucketBalance M b (spT.get 8 b) (smT.get 8 b) (outT.get 8 b) (inT.get 8 b) l = true →
                ∀ x < l, ¬ (b = 0 ∧ x = 0) →
                  swarLe 64 M ((spT.get 8 b).get 8 x + (inT.get 8 b).get 8 x)
                              ((smT.get 8 b).get 8 x + (outT.get 8 b).get 8 x) = true := by
              intro l; induction l with
              | zero => intro _ x hx; omega
              | succ l ihl =>
                intro hl x hx hxnz
                unfold checkBucketBalance at hl; simp only [Bool.and_eq_true] at hl
                by_cases hx' : x = l
                · subst hx'
                  have h1 := hl.1
                  simp only [Bool.and_eq_true, beq_iff_eq] at h1
                  rw [if_neg hxnz] at h1; exact h1
                · exact ihl hl.2 x (by omega) hxnz
            exact h2 256 h.1 lo hlo hnz
          · exact ih h.2 b (by omega) lo hlo hnz
      exact h1 202 hacc
    let f : ℕ → ℝ := fun v => orbitVal 4 5 g (BTree.get 16 orbCodeTree v)
    obtain ⟨ho1, hi1, hpot⟩ := accumMasterFlow_inv (f := f) hj
      zeroBucketTree_wf zeroBucketTree_wf
      (fun b _ => by rw [zeroBucketTree_get]; exact zeroBTree_wf 8)
      (fun b _ => by rw [zeroBucketTree_get]; exact zeroBTree_wf 8)
      (by positivity) (fun _ _ => by simp [lane])
      (fun b _ lo _ => by rw [zeroBucketTree_get, zeroBTree_get]; exact ⟨by positivity, fun _ _ => le_rfl⟩)
      (fun b _ lo _ => by rw [zeroBucketTree_get, zeroBTree_get]; exact ⟨by positivity, fun _ _ => le_rfl⟩)
      hblocks_lt (fun blk hblk e he => hedges blk hblk e he g hg0) hfw_b hres
    -- Rewrite `∑ v < 202 * 256` as double sum `∑ b < 202, ∑ lo < 256`
    have hdbl : ∑ v ∈ Finset.range (202 * 256), f v * ((lane 64 j (get2L spT v) : ℝ) - (lane 64 j (get2L smT v) : ℝ)) =
        ∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
          f (256 * b + lo) * ((lane 64 j ((spT.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((smT.get 8 b).get 8 lo) : ℝ)) := by
      have hgen : ∀ k, ∑ v ∈ Finset.range (k * 256), f v * ((lane 64 j (get2L spT v) : ℝ) - (lane 64 j (get2L smT v) : ℝ)) =
          ∑ b ∈ Finset.range k, ∑ lo ∈ Finset.range 256,
            f (256 * b + lo) * ((lane 64 j ((spT.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((smT.get 8 b).get 8 lo) : ℝ)) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ (n := k), ih, add_right_inj]
          apply Finset.sum_congr rfl; intro lo hlo
          have hlo' : lo < 256 := Finset.mem_range.mp hlo
          unfold get2L
          have hdiv : (k * 256 + lo) / 256 = k := by omega
          have hmod : (k * 256 + lo) % 256 = lo := by omega
          rw [hdiv, hmod, Nat.mul_comm 256 k]
      exact hgen 202
    rw [hdbl]
    -- Compare term-by-term with `hpot` (where `ot0, it0` are `zeroBucketTree`, so `lane = 0`)
    have hpot' : ∑ b ∈ Finset.range 202, ∑ lo ∈ Finset.range 256,
        f (256 * b + lo) * ((lane 64 j ((outT.get 8 b).get 8 lo) : ℝ) - (lane 64 j ((inT.get 8 b).get 8 lo) : ℝ)) ≤ 0 := by
      have h0 : lane 64 j 0 = 0 := by simp [lane]
      simpa only [zeroBucketTree_get, zeroBTree_get, h0, Nat.cast_zero, sub_zero] using hpot
    refine le_trans ?_ hpot'
    apply Finset.sum_le_sum; intro b hb
    have hb' : b < 202 := Finset.mem_range.mp hb
    apply Finset.sum_le_sum; intro lo hlo
    have hlo' : lo < 256 := Finset.mem_range.mp hlo
    by_cases h0 : b = 0 ∧ lo = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [f, hgbot]
    · have hf_nn : 0 ≤ f (256 * b + lo) := orbitVal_nonneg hg0 _
      apply mul_le_mul_of_nonneg_left _ hf_nn
      have hdb := hdem_b b hb' lo hlo'
      have hsp_l : ∀ m < M, lane 64 m ((spT.get 8 b).get 8 lo) < 2 ^ 54 := fun m hm =>
        lane_lt_of_guardMask (W := 54) (G := 10) hdb.2.1 hm
      have hsm_l : ∀ m < M, lane 64 m ((smT.get 8 b).get 8 lo) < 2 ^ 54 := fun m hm =>
        lane_lt_of_guardMask (W := 54) (G := 10) hdb.2.2.2 hm
      have hin_b := hi1 b hb' lo hlo'
      have hout_b := ho1 b hb' lo hlo'
      have hno_L : ∀ m < M, lane 64 m ((spT.get 8 b).get 8 lo) + lane 64 m ((inT.get 8 b).get 8 lo) < 2 ^ 64 := fun m hm => by
        have := hsp_l m hm; have := hin_b.2 m hm; omega
      have hno_R : ∀ m < M, lane 64 m ((smT.get 8 b).get 8 lo) + lane 64 m ((outT.get 8 b).get 8 lo) < 2 ^ 64 := fun m hm => by
        have := hsm_l m hm; have := hout_b.2 m hm; omega
      obtain ⟨hL_lt, hL_add⟩ := lane_add_no_carry hdb.1 hin_b.1 hno_L
      obtain ⟨hR_lt, hR_add⟩ := lane_add_no_carry hdb.2.2.1 hout_b.1 hno_R
      have hL_63 : ∀ m < M, lane 64 m ((spT.get 8 b).get 8 lo + (inT.get 8 b).get 8 lo) < 2 ^ 63 := fun m hm => by
        rw [hL_add m hm]; have := hsp_l m hm; have := hin_b.2 m hm; omega
      have hR_63 : ∀ m < M, lane 64 m ((smT.get 8 b).get 8 lo + (outT.get 8 b).get 8 lo) < 2 ^ 63 := fun m hm => by
        rw [hR_add m hm]; have := hsm_l m hm; have := hout_b.2 m hm; omega
      have hle := lane_le_of_swarLe (L := 64) (by omega) hL_lt hR_lt hL_63 hR_63 (hbal_b b hb' lo hlo' h0) j hj
      rw [hL_add j hj, hR_add j hj] at hle
      have hleR : ((lane 64 j ((spT.get 8 b).get 8 lo) : ℝ) + (lane 64 j ((inT.get 8 b).get 8 lo) : ℝ)) ≤
          ((lane 64 j ((smT.get 8 b).get 8 lo) : ℝ) + (lane 64 j ((outT.get 8 b).get 8 lo) : ℝ)) := by
        exact_mod_cast hle
      linarith

/-! ### Part 5: `StepCert4x5Fast` & Master Theorem `critical_le_of_4x5_fast_cert` -/

/-- Fast certificate for one `QuadStep4x5` step, storing the proved `Prop` `hruns_nonpos`
directly so per-step `.c` files are ~1 KB. -/
structure StepCert4x5Fast (gc : GeomCert4x5) where
  st : QuadStep4x5
  hstd : IsStdGrid st
  hcLo : 0 < st.cLo
  hcHi : 0 < st.cHi
  hwPos : 0 < st.wDenom
  hwLo_sum : ∑ j : Fin 4, sqOrbSize4x5 j * st.wLo j = st.wDenom
  hwHi_sum : ∑ j : Fin 4, sqOrbSize4x5 j * st.wHi j = st.wDenom
  hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi
  hpLo_le : st.pLoNum ≤ st.denom
  hruns_nonpos : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (g : TileCfg 4 5 → ℝ), (∀ τ, 0 ≤ g τ) → (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) → g (botCfg 4 5) = 0 →
      (gc.allRuns.map (runEval4x5 gc.orbCodeTree g (stepΦm st x) (stepΦc st x) (stepΦa st x) (stepΦd st x))).sum ≤ 0

theorem local_tile_nonpos_of_fast_cert (gc : GeomCert4x5) (sc : StepCert4x5Fast gc)
    {t : ℝ} (ht : t ∈ Set.Icc sc.st.sLo sc.st.sHi)
    (g : TileCfg 4 5 → ℝ)
    (hg0 : ∀ τ, 0 ≤ g τ)
    (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) :
    ∑ τ : TileCfg 4 5, g τ *
      (sc.st.pDerivOf t * (∑ i : TileSite 4 5, sc.st.uOf t i * tileDWeightSite 4 5 (sc.st.pOf t) t i τ) +
       (1 : ℝ) * (∑ j : TileSq 4 5, sc.st.wOf t j * tileDWeightSq 4 5 (sc.st.pOf t) t j τ)) ≤ 0 := by
  refine local_tile_of_D2Inv (sc.st.pOf t) t (sc.st.pDerivOf t) 1
    (sc.st.uOf t) (sc.st.uOf_flipX t) (sc.st.uOf_flipY t)
    (sc.st.wOf t) (sc.st.wOf_flipX t) (sc.st.wOf_flipY t) ?_ g hg0 hg_mono
  intro g' hg'0 hg'_mono hg'X hg'Y
  let bot : TileCfg 4 5 := botCfg 4 5
  let g'' : TileCfg 4 5 → ℝ := fun τ => g' τ - g' bot
  have hg''_bot : g'' bot = 0 := sub_self _
  have hg''_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g'' τ₁ ≤ g'' τ₂ :=
    fun τ₁ τ₂ hle => sub_le_sub_right (hg'_mono τ₁ τ₂ hle) _
  have hg''0 : ∀ τ, 0 ≤ g'' τ := by
    intro τ; dsimp only [g'']
    have hbot_le : PartLe bot τ := by
      intro b₁ b₂ _ _ hr; exfalso; have := hr.1; simp [bot, botCfg] at this
    linarith [hg'_mono bot τ hbot_le]
  have hg''X : ∀ τ, g'' (tileFlipX τ) = g'' τ := fun τ => by dsimp only [g'']; rw [hg'X τ]
  have hg''Y : ∀ τ, g'' (tileFlipY τ) = g'' τ := fun τ => by dsimp only [g'']; rw [hg'Y τ]
  rw [tile_sum_shift_bot (sc.st.pOf t) t (sc.st.pDerivOf t) 1 (sc.st.uOf t) (sc.st.wOf t) g']
  have hscale_pos : (0 : ℝ) < (sc.st.wDenom : ℝ) * polyScaleConst := by
    apply mul_pos (Nat.cast_pos.mpr sc.hwPos)
    unfold polyScaleConst pDenom4x5 sDenom4x5; norm_num
  suffices hscaled : (sc.st.wDenom : ℝ) * polyScaleConst *
      ∑ τ : TileCfg 4 5, g'' τ *
        (sc.st.pDerivOf t * (∑ i : TileSite 4 5, sc.st.uOf t i * tileDWeightSite 4 5 (sc.st.pOf t) t i τ) +
         (1 : ℝ) * (∑ j : TileSq 4 5, sc.st.wOf t j * tileDWeightSq 4 5 (sc.st.pOf t) t j τ)) ≤ 0 by
    nlinarith
  set x := sc.st.xOf t
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    have hds : sc.st.ds = 1 / 20 := by
      unfold QuadStep4x5.ds QuadStep4x5.sHi QuadStep4x5.sLo
      rw [sc.hstd.1, sc.hstd.2.2.2.1]; push_cast; ring
    have hds_pos : (0 : ℝ) < sc.st.ds := by rw [hds]; norm_num
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hds_pos),
           by dsimp only [x]; unfold QuadStep4x5.xOf; rw [div_le_one hds_pos]; unfold QuadStep4x5.ds; linarith [ht.2]⟩
  rw [local_tile_eq_canon_sum_wordEval sc.st sc.hstd sc.hcLo sc.hcHi sc.hwPos ht g'' hg''_mono hg''X hg''Y]
  have htA_eq := sumBTree_tA_eq_canon_sum gc.htA_chk
    (wordEval4x5 g'' (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x))
    (by unfold wordEval4x5; simp)
  simp only [beq_iff_eq] at htA_eq
  rw [← htA_eq, gc.hbenes _]
  rw [sumBTree_tB_eq_allRuns gc.orbCodeTree gc.tB gc.htB_wf gc.nActive gc.hnActive gc.leafRuns
    g'' hg''_mono hg''X hg''Y (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x)
    (fun idx hidx => gc.hactive idx hidx g'' _ _ _ _ hg''_mono hg''X hg''Y) gc.hpad]
  have hall_eq : (gc.allRuns.map (runEval4x5 gc.orbCodeTree g'' (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x))).sum =
      ∑ idx ∈ Finset.range gc.nActive,
        ((gc.leafRuns idx).map (runEval4x5 gc.orbCodeTree g'' (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x))).sum := by
    unfold GeomCert4x5.allRuns
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    have hrange : ∀ (n : ℕ) (f : ℕ → ℝ), ((List.range n).map f).sum = ∑ idx ∈ Finset.range n, f idx := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    exact hrange gc.nActive _
  rw [← hall_eq]
  exact sc.hruns_nonpos x hx g'' hg''0 hg''_mono hg''X hg''Y hg''_bot

/-- **Fast Master 4×5 Upper-Bound Theorem**: given the shared geometric certificate `gc` and
10 verified `StepCert4x5Fast` step certificates, proves `criticalProbability ≤ p₀`. -/
theorem critical_le_of_4x5_fast_cert
    (gc : GeomCert4x5)
    (p₀ : unitInterval)
    (steps : Fin 10 → StepCert4x5Fast gc)
    (hs_grid : ∀ k : Fin 10, (steps k).st.sLoNum = k.val * 500000000)
    (hp_start : (steps 0).st.pLo = (p₀ : ℝ))
    (hp_end : (steps 9).st.pHi = 1 / 2)
    (hp_join : ∀ (k : ℕ) (hk : k + 1 < 10),
      (steps ⟨k, by omega⟩).st.pHiNum = (steps ⟨k + 1, hk⟩).st.pLoNum) :
    (criticalProbability : ℝ) ≤ (p₀ : ℝ) := by
  let s_grid : Fin 11 → ℝ := fun k => (k.val : ℝ) / 20
  have hsLo_eq : ∀ k : Fin 10, (steps k).st.sLo = s_grid k.castSucc := by
    intro k; unfold QuadStep4x5.sLo; rw [hs_grid k, (steps k).hstd.1]
    dsimp only [s_grid]; simp [Fin.val_castSucc]; ring
  have hsHi_eq : ∀ k : Fin 10, (steps k).st.sHi = s_grid k.succ := by
    intro k; unfold QuadStep4x5.sHi
    have h1 := (steps k).hstd.2.2.2.1; rw [hs_grid k] at h1
    rw [h1, (steps k).hstd.1]; dsimp only [s_grid]; simp [Fin.val_succ]; ring
  have hds_eq : ∀ k : Fin 10, (steps k).st.ds = 1 / 20 := by
    intro k; unfold QuadStep4x5.ds
    rw [hsLo_eq k, hsHi_eq k]; dsimp only [s_grid]; simp [Fin.val_castSucc, Fin.val_succ]; ring
  have hds_ne : ∀ k : Fin 10, (steps k).st.ds ≠ 0 := fun k => by rw [hds_eq k]; positivity
  have hpLo_real : ∀ k : Fin 10,
      (steps k).st.pLo = (steps k).st.pHi +
        (steps k).st.ds * (((steps k).st.cLo : ℝ) + ((steps k).st.cHi : ℝ)) / (2 * ((steps k).st.wDenom : ℝ)) := by
    intro k
    have h4 : (4 : ℝ) * ((steps k).st.pLoNum : ℝ) =
        4 * ((steps k).st.pHiNum : ℝ) + ((steps k).st.cLo : ℝ) + ((steps k).st.cHi : ℝ) := by
      exact_mod_cast (steps k).hpLo_eq
    unfold QuadStep4x5.pLo QuadStep4x5.pHi
    rw [hds_eq k, (steps k).hstd.1, (steps k).hstd.2.1]; push_cast; linarith
  have hxOf_mem : ∀ (k : Fin 10) (t : ℝ), t ∈ Set.Icc (steps k).st.sLo (steps k).st.sHi →
      (steps k).st.xOf t ∈ Set.Icc (0 : ℝ) 1 := by
    intro k t ht
    have hds_pos : (0 : ℝ) < (steps k).st.ds := by rw [hds_eq k]; norm_num
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hds_pos),
           by unfold QuadStep4x5.xOf; rw [div_le_one hds_pos]; unfold QuadStep4x5.ds; linarith [ht.2]⟩
  refine critical_le_of_piecewise_tile 4 5 10 (by omega) (by omega) (by omega) p₀
    s_grid (by simp [s_grid]) (by simp [s_grid]; norm_num)
    (fun k => by dsimp only [s_grid]; simp [Fin.val_castSucc, Fin.val_succ]; linarith)
    (fun k t => (steps k).st.pOf t) (fun k t => (steps k).st.pDerivOf t)
    ?_ ?_ ?_ ?_ ?_
    (fun k t => (steps k).st.uOf t) ?_
    (fun k t => (steps k).st.wOf t) ?_
    ?_
  · have hs0 : (steps 0).st.sLo = 0 := by rw [hsLo_eq 0]; simp [s_grid]
    change (steps 0).st.pOf 0 = (p₀ : ℝ)
    rw [← hs0, (steps 0).st.pOf_sLo (hpLo_real 0), hp_start]
  · have hs9 : (steps 9).st.sHi = 1 / 2 := by rw [hsHi_eq 9]; simp [s_grid]; norm_num
    change (steps 9).st.pOf (1 / 2) = 1 / 2
    rw [← hs9, (steps 9).st.pOf_sHi (hds_ne 9), hp_end, hs9]
  · intro k hk
    have hhi : (steps ⟨k, by omega⟩).st.sHi = s_grid ⟨k + 1, by omega⟩ := hsHi_eq ⟨k, by omega⟩
    have hlo : (steps ⟨k + 1, hk⟩).st.sLo = s_grid ⟨k + 1, by omega⟩ := hsLo_eq ⟨k + 1, hk⟩
    rw [← hhi, (steps ⟨k, by omega⟩).st.pOf_sHi (hds_ne ⟨k, by omega⟩),
        hhi, ← hlo, (steps ⟨k + 1, hk⟩).st.pOf_sLo (hpLo_real ⟨k + 1, hk⟩)]
    unfold QuadStep4x5.pHi QuadStep4x5.pLo
    rw [hp_join k hk, (steps ⟨k, by omega⟩).hstd.1, (steps ⟨k + 1, hk⟩).hstd.1]
  · intro k t _
    exact (steps k).st.hasDerivAt_pOf (hds_ne k) (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (steps k).hwPos)) t
  · intro k t ht
    rw [← hsLo_eq k, ← hsHi_eq k] at ht
    have hpHi0 : (0 : ℝ) ≤ (steps k).st.pHi := by unfold QuadStep4x5.pHi; positivity
    have hpLo1 : (steps k).st.pLo ≤ 1 := by
      unfold QuadStep4x5.pLo
      have hd : (0 : ℝ) < ((steps k).st.denom : ℝ) := by rw [(steps k).hstd.1]; norm_num
      rw [div_le_one hd]; exact_mod_cast (steps k).hpLo_le
    exact (steps k).st.pOf_bounds hpHi0 hpLo1 (hpLo_real k)
      (by rw [hds_eq k]; norm_num) (Nat.cast_pos.mpr (steps k).hwPos) (hxOf_mem k t ht)
  · intro k t ht
    rw [← hsLo_eq k, ← hsHi_eq k] at ht
    exact (steps k).st.sum_uOf (steps k).hcLo (steps k).hcHi (hxOf_mem k t ht)
  · intro k t _
    exact (steps k).st.sum_wOf (steps k).hwPos (steps k).hwLo_sum (steps k).hwHi_sum t
  · intro k t ht g hg0 hg_mono
    rw [← hsLo_eq k, ← hsHi_eq k] at ht
    exact local_tile_nonpos_of_fast_cert gc (steps k) ht g hg0 hg_mono

end SquareSite.Upper.Tile4x5FastStep
