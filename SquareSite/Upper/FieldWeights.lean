module

public import SquareSite.Upper.OrbitTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Integer 4-Factor Field Weights and Bernoulli Bridges

Provides O(1) kernel-computable integer tile weights for:
- 4-factor correlated fields `Field4Int` (`wA` of size 512 with denominator `2 * 10^9`,
  `wB`, `wC` of size 8 with denominator `10^9`, `wD` of size 2 with denominator `10^9`,
  giving exact tile denominator `2 * 10^36`),
- i.i.d. Bernoulli(num/den) tiles `bern16Int`,
together with exact bridges to `Block4x4.factorWeightTgt`, `Block4x4.factorWeightSrc`,
`Block4x4.bern16`, and `τ`-invariance checks.
-/

@[expose] public section

open Classical BigOperators
open SquareSite.Upper.Block4x4 SquareSite.Upper.OrbitTransport

namespace SquareSite.Upper.FieldWeights

/-- Capacity-512 8-ary tree of `Nat`s for O(1) lookup of `wA : Fin 512 → ℕ`. -/
abbrev Tree512 := N8 (N8 (N8 ℕ))

def Tree512.get (t : Tree512) (i : ℕ) : ℕ :=
  N8.get (N8.get (N8.get t (i >>> 6)) ((i >>> 3) &&& 7)) (i &&& 7)

/-- Exact integer specification of a 4-factor correlated field with common denominator `2 * 10^36`.
`wA` sums to `2 * 10^9`, `wB` and `wC` each sum to `10^9`, and `wD0 + wD1 = 10^9`. -/
structure Field4Int where
  wA : Tree512
  wB : N8 ℕ
  wC : N8 ℕ
  wD0 : ℕ
  wD1 : ℕ

abbrev Q_FIELD : ℕ := 1000000000
abbrev D_FIELD : ℕ := 2000000000000000000000000000000000000  -- 2 * 10^36

/-- Transpose a 9-bit 3×3 mask `(x, y) ↦ (y, x)`. -/
def tau9 (a : ℕ) : ℕ :=
  (a &&& 0x111) |||
  (((a &&& 0x002) <<< 2) ||| ((a &&& 0x004) <<< 4) ||| ((a &&& 0x020) <<< 2)) |||
  (((a &&& 0x008) >>> 2) ||| ((a &&& 0x040) >>> 4) ||| ((a &&& 0x080) >>> 2))

/-- Fast bitwise extraction of `(a, b, c, d)` for target (`T_r`) orientation. -/
def extractTgtA (m : ℕ) : ℕ :=
  ((m >>> 5) &&& 7) ||| (((m >>> 9) &&& 7) <<< 3) ||| (((m >>> 13) &&& 7) <<< 6)

def extractTgtB (m : ℕ) : ℕ := (m >>> 1) &&& 7

def extractTgtC (m : ℕ) : ℕ :=
  ((m >>> 4) &&& 1) ||| (((m >>> 8) &&& 1) <<< 1) ||| (((m >>> 12) &&& 1) <<< 2)

def extractTgtD (m : ℕ) : ℕ := m &&& 1

/-- Fast bitwise extraction of `(a, b, c, d)` for source (`T_{r+1}`) orientation. -/
def extractSrcA (m : ℕ) : ℕ :=
  (m &&& 7) ||| (((m >>> 4) &&& 7) <<< 3) ||| (((m >>> 8) &&& 7) <<< 6)

def extractSrcB (m : ℕ) : ℕ := (m >>> 12) &&& 7

def extractSrcC (m : ℕ) : ℕ :=
  ((m >>> 3) &&& 1) ||| (((m >>> 7) &&& 1) <<< 1) ||| (((m >>> 11) &&& 1) <<< 2)

def extractSrcD (m : ℕ) : ℕ := (m >>> 15) &&& 1

/-- Integer weight of mask `m` in target (`T_r`) orientation (scaled by `scale`). -/
def fieldTgtInt (f : Field4Int) (scale : ℕ) (m : ℕ) : ℕ :=
  let wa := f.wA.get (extractTgtA m)
  let wb := f.wB.get (extractTgtB m)
  let wc := f.wC.get (extractTgtC m)
  let wd := if extractTgtD m == 0 then f.wD0 else f.wD1
  scale * (wa * wb * wc * wd)

/-- Integer weight of mask `m` in source (`T_{r+1}`) orientation (scaled by `scale`). -/
def fieldSrcInt (f : Field4Int) (scale : ℕ) (m : ℕ) : ℕ :=
  let wa := f.wA.get (extractSrcA m)
  let wb := f.wB.get (extractSrcB m)
  let wc := f.wC.get (extractSrcC m)
  let wd := if extractSrcD m == 0 then f.wD0 else f.wD1
  scale * (wa * wb * wc * wd)

/-- Real-valued factor laws derived from `Field4Int`. -/
noncomputable def fieldWA (f : Field4Int) (a : Fin 512) : ℝ :=
  (f.wA.get a.val : ℝ) / ((2 * Q_FIELD : ℕ) : ℝ)

noncomputable def fieldWB (f : Field4Int) (b : Fin 8) : ℝ :=
  (f.wB.get b.val : ℝ) / (Q_FIELD : ℝ)

noncomputable def fieldWC (f : Field4Int) (c : Fin 8) : ℝ :=
  (f.wC.get c.val : ℝ) / (Q_FIELD : ℝ)

noncomputable def fieldWD (f : Field4Int) (d : Fin 2) : ℝ :=
  ((if d.val == 0 then f.wD0 else f.wD1 : ℕ) : ℝ) / (Q_FIELD : ℝ)

/-- Kernel-computable check that `f : Field4Int` has valid marginals and `τ`-symmetry. -/
def checkField4Int (f : Field4Int) : Bool :=
  let sumA := (List.range 512).foldl (fun acc a ↦ acc + f.wA.get a) 0
  let sumB := (List.range 8).foldl (fun acc b ↦ acc + f.wB.get b) 0
  let sumC := (List.range 8).foldl (fun acc c ↦ acc + f.wC.get c) 0
  let symA := (List.range 512).all (fun a ↦ f.wA.get a == f.wA.get (tau9 a))
  let symBC := (List.range 8).all (fun b ↦ f.wB.get b == f.wC.get b)
  (sumA == 2 * Q_FIELD) && (sumB == Q_FIELD) && (sumC == Q_FIELD) &&
  (f.wD0 + f.wD1 == Q_FIELD) && symA && symBC

/-! ### Bit-extraction equivalence between `extractTgt*`/`extractSrc*` and `unpackTgt4`/`unpackSrc4` -/

private theorem bit16_packTgt4' (f : Factor4) (i : Fin 16) :
    bit16 (packTgt4 f) i =
      if i.val % 4 == 0 && i.val / 4 == 0 then bitN f.2.2.2 0
      else if i.val / 4 == 0 then bitN f.2.1 (i.val % 4 - 1)
      else if i.val % 4 == 0 then bitN f.2.2.1 (i.val / 4 - 1)
      else bitN f.1 ((i.val / 4 - 1) * 3 + (i.val % 4 - 1)) :=
  congrFun (mask16Equiv.apply_symm_apply _) i

private theorem bit16_packSrc4' (f : Factor4) (i : Fin 16) :
    bit16 (packSrc4 f) i =
      if i.val % 4 == 3 && i.val / 4 == 3 then bitN f.2.2.2 0
      else if i.val / 4 == 3 then bitN f.2.1 (i.val % 4)
      else if i.val % 4 == 3 then bitN f.2.2.1 (i.val / 4)
      else bitN f.1 ((i.val / 4) * 3 + (i.val % 4)) :=
  congrFun (mask16Equiv.apply_symm_apply _) i

private theorem bitNat_extractTgtA (m : Fin 65536) (j : Fin 9) :
    (extractTgtA m.val).testBit j.val = (unpackTgt4 m).1.val.testBit j.val := by
  have h1 : (unpackTgt4 m).1.val.testBit j.val =
      bit16 m ⟨(j.val / 3 + 1) * 4 + (j.val % 3 + 1), by omega⟩ := by
    have h := congrArg (fun x ↦ x) (packTgt4_unpackTgt4 m)
    have hb := congrArg (fun x ↦ bit16 x ⟨(j.val / 3 + 1) * 4 + (j.val % 3 + 1), by omega⟩) h
    have hpt : bit16 (packTgt4 (unpackTgt4 m)) ⟨(j.val / 3 + 1) * 4 + (j.val % 3 + 1), by omega⟩ =
        bitN (unpackTgt4 m).1 j.val := by
      rw [bit16_packTgt4']
      have hx : ((j.val / 3 + 1) * 4 + (j.val % 3 + 1)) % 4 = j.val % 3 + 1 := by omega
      have hy : ((j.val / 3 + 1) * 4 + (j.val % 3 + 1)) / 4 = j.val / 3 + 1 := by omega
      simp [hx, hy, show (j.val / 3) * 3 + j.val % 3 = j.val by omega]
    rw [hpt] at hb
    rw [← hb]
    unfold bitN
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    cases ((unpackTgt4 m).1.val / 2 ^ j.val) % 2 with | zero => rfl | succ n => cases n <;> rfl
  rw [h1]
  have htb : ∀ x k, (((x >>> k) &&& 1) == 1) = x.testBit k := fun x k ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    cases (x / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
  unfold extractTgtA bit16
  rw [htb]
  fin_cases j <;>
    (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
     simp [Nat.testBit_eq_decide_div_mod_eq])

theorem extractTgtA_eq (m : Fin 65536) : extractTgtA m.val = (unpackTgt4 m).1.val := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 9
  · exact bitNat_extractTgtA m ⟨k, hk⟩
  · have h1 : extractTgtA m.val < 2 ^ 9 := by
      unfold extractTgtA
      have a : (m.val >>> 5) &&& 7 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
      have b : ((m.val >>> 9) &&& 7) <<< 3 < 512 := by
        have : (m.val >>> 9) &&& 7 ≤ 7 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      have c : ((m.val >>> 13) &&& 7) <<< 6 < 512 := by
        have : (m.val >>> 13) &&& 7 ≤ 7 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      exact Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) a b) c
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (unpackTgt4 m).1.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 9 ≤ k)))]

theorem extractTgtB_eq (m : Fin 65536) : extractTgtB m.val = (unpackTgt4 m).2.1.val := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 3
  · have h1 : (unpackTgt4 m).2.1.val.testBit k = bit16 m ⟨k + 1, by omega⟩ := by
      have hb := congrArg (fun x ↦ bit16 x ⟨k + 1, by omega⟩) (packTgt4_unpackTgt4 m)
      have hpt : bit16 (packTgt4 (unpackTgt4 m)) ⟨k + 1, by omega⟩ = bitN (unpackTgt4 m).2.1 k := by
        rw [bit16_packTgt4']
        have hx : (k + 1) % 4 = k + 1 := by omega
        have hy : (k + 1) / 4 = 0 := by omega
        simp [hx, hy]
      rw [hpt] at hb; rw [← hb]; unfold bitN
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases ((unpackTgt4 m).2.1.val / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
    rw [h1]
    have htb : ∀ x j, (((x >>> j) &&& 1) == 1) = x.testBit j := fun x j ↦ by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases (x / 2 ^ j) % 2 with | zero => rfl | succ n => cases n <;> rfl
    unfold extractTgtB bit16; rw [htb]
    interval_cases k <;> (simp only [Nat.testBit_and, Nat.testBit_shiftRight]; simp [Nat.testBit_eq_decide_div_mod_eq])
  · have h1 : extractTgtB m.val < 2 ^ 3 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (unpackTgt4 m).2.1.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ k)))]

theorem extractTgtC_eq (m : Fin 65536) : extractTgtC m.val = (unpackTgt4 m).2.2.1.val := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 3
  · have h1 : (unpackTgt4 m).2.2.1.val.testBit k = bit16 m ⟨(k + 1) * 4, by omega⟩ := by
      have hb := congrArg (fun x ↦ bit16 x ⟨(k + 1) * 4, by omega⟩) (packTgt4_unpackTgt4 m)
      have hpt : bit16 (packTgt4 (unpackTgt4 m)) ⟨(k + 1) * 4, by omega⟩ = bitN (unpackTgt4 m).2.2.1 k := by
        rw [bit16_packTgt4']
        have hx : ((k + 1) * 4) % 4 = 0 := by omega
        have hy : ((k + 1) * 4) / 4 = k + 1 := by omega
        simp [hx, hy]
      rw [hpt] at hb; rw [← hb]; unfold bitN
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases ((unpackTgt4 m).2.2.1.val / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
    rw [h1]
    have htb : ∀ x j, (((x >>> j) &&& 1) == 1) = x.testBit j := fun x j ↦ by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases (x / 2 ^ j) % 2 with | zero => rfl | succ n => cases n <;> rfl
    unfold extractTgtC bit16; rw [htb]
    interval_cases k <;> (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]; simp [Nat.testBit_eq_decide_div_mod_eq])
  · have h1 : extractTgtC m.val < 2 ^ 3 := by
      unfold extractTgtC
      have a : (m.val >>> 4) &&& 1 < 8 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
      have b : ((m.val >>> 8) &&& 1) <<< 1 < 8 := by
        have : (m.val >>> 8) &&& 1 ≤ 1 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      have c : ((m.val >>> 12) &&& 1) <<< 2 < 8 := by
        have : (m.val >>> 12) &&& 1 ≤ 1 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      exact Nat.or_lt_two_pow (n := 3) (Nat.or_lt_two_pow (n := 3) a b) c
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (unpackTgt4 m).2.2.1.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ k)))]

theorem extractTgtD_eq (m : Fin 65536) : extractTgtD m.val = (unpackTgt4 m).2.2.2.val := by
  unfold extractTgtD unpackTgt4 bit16
  simp only [Fin.val_zero, Nat.shiftRight_zero, Nat.and_one_is_mod]
  have hlt : m.val % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (m.val % 2) <;> rfl

private theorem bitNat_extractSrcA (m : Fin 65536) (j : Fin 9) :
    (extractSrcA m.val).testBit j.val = (unpackSrc4 m).1.val.testBit j.val := by
  have h1 : (unpackSrc4 m).1.val.testBit j.val =
      bit16 m ⟨(j.val / 3) * 4 + (j.val % 3), by omega⟩ := by
    have hb := congrArg (fun x ↦ bit16 x ⟨(j.val / 3) * 4 + (j.val % 3), by omega⟩) (packSrc4_unpackSrc4 m)
    have hpt : bit16 (packSrc4 (unpackSrc4 m)) ⟨(j.val / 3) * 4 + (j.val % 3), by omega⟩ =
        bitN (unpackSrc4 m).1 j.val := by
      rw [bit16_packSrc4']
      have hx : ((j.val / 3) * 4 + j.val % 3) % 4 = j.val % 3 := by omega
      have hy : ((j.val / 3) * 4 + j.val % 3) / 4 = j.val / 3 := by omega
      have hx3 : j.val % 3 ≠ 3 := by omega
      have hy3 : j.val / 3 ≠ 3 := by omega
      simp [hx, hy, hx3, hy3, show (j.val / 3) * 3 + j.val % 3 = j.val by omega]
    rw [hpt] at hb; rw [← hb]; unfold bitN
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    cases ((unpackSrc4 m).1.val / 2 ^ j.val) % 2 with | zero => rfl | succ n => cases n <;> rfl
  rw [h1]
  have htb : ∀ x k, (((x >>> k) &&& 1) == 1) = x.testBit k := fun x k ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    cases (x / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
  unfold extractSrcA bit16; rw [htb]
  fin_cases j <;>
    (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
     simp [Nat.testBit_eq_decide_div_mod_eq])

theorem extractSrcA_eq (m : Fin 65536) : extractSrcA m.val = (unpackSrc4 m).1.val := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 9
  · exact bitNat_extractSrcA m ⟨k, hk⟩
  · have h1 : extractSrcA m.val < 2 ^ 9 := by
      unfold extractSrcA
      have a : m.val &&& 7 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
      have b : ((m.val >>> 4) &&& 7) <<< 3 < 512 := by
        have : (m.val >>> 4) &&& 7 ≤ 7 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      have c : ((m.val >>> 8) &&& 7) <<< 6 < 512 := by
        have : (m.val >>> 8) &&& 7 ≤ 7 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      exact Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) a b) c
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (unpackSrc4 m).1.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 9 ≤ k)))]

theorem extractSrcB_eq (m : Fin 65536) : extractSrcB m.val = (unpackSrc4 m).2.1.val := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 3
  · have h1 : (unpackSrc4 m).2.1.val.testBit k = bit16 m ⟨12 + k, by omega⟩ := by
      have hb := congrArg (fun x ↦ bit16 x ⟨12 + k, by omega⟩) (packSrc4_unpackSrc4 m)
      have hpt : bit16 (packSrc4 (unpackSrc4 m)) ⟨12 + k, by omega⟩ = bitN (unpackSrc4 m).2.1 k := by
        rw [bit16_packSrc4']
        have hx : (12 + k) % 4 = k := by omega
        have hy : (12 + k) / 4 = 3 := by omega
        have hx3 : k ≠ 3 := by omega
        simp [hx, hy, hx3]
      rw [hpt] at hb; rw [← hb]; unfold bitN
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases ((unpackSrc4 m).2.1.val / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
    rw [h1]
    have htb : ∀ x j, (((x >>> j) &&& 1) == 1) = x.testBit j := fun x j ↦ by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases (x / 2 ^ j) % 2 with | zero => rfl | succ n => cases n <;> rfl
    unfold extractSrcB bit16; rw [htb]
    interval_cases k <;> (simp only [Nat.testBit_and, Nat.testBit_shiftRight]; simp [Nat.testBit_eq_decide_div_mod_eq])
  · have h1 : extractSrcB m.val < 2 ^ 3 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (unpackSrc4 m).2.1.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ k)))]

theorem extractSrcC_eq (m : Fin 65536) : extractSrcC m.val = (unpackSrc4 m).2.2.1.val := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 3
  · have h1 : (unpackSrc4 m).2.2.1.val.testBit k = bit16 m ⟨k * 4 + 3, by omega⟩ := by
      have hb := congrArg (fun x ↦ bit16 x ⟨k * 4 + 3, by omega⟩) (packSrc4_unpackSrc4 m)
      have hpt : bit16 (packSrc4 (unpackSrc4 m)) ⟨k * 4 + 3, by omega⟩ = bitN (unpackSrc4 m).2.2.1 k := by
        rw [bit16_packSrc4']
        have hx : (k * 4 + 3) % 4 = 3 := by omega
        have hy : (k * 4 + 3) / 4 = k := by omega
        have hy3 : k ≠ 3 := by omega
        simp [hx, hy, hy3]
      rw [hpt] at hb; rw [← hb]; unfold bitN
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases ((unpackSrc4 m).2.2.1.val / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
    rw [h1]
    have htb : ∀ x j, (((x >>> j) &&& 1) == 1) = x.testBit j := fun x j ↦ by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      cases (x / 2 ^ j) % 2 with | zero => rfl | succ n => cases n <;> rfl
    unfold extractSrcC bit16; rw [htb]
    interval_cases k <;> (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]; simp [Nat.testBit_eq_decide_div_mod_eq])
  · have h1 : extractSrcC m.val < 2 ^ 3 := by
      unfold extractSrcC
      have a : (m.val >>> 3) &&& 1 < 8 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
      have b : ((m.val >>> 7) &&& 1) <<< 1 < 8 := by
        have : (m.val >>> 7) &&& 1 ≤ 1 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      have c : ((m.val >>> 11) &&& 1) <<< 2 < 8 := by
        have : (m.val >>> 11) &&& 1 ≤ 1 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
      exact Nat.or_lt_two_pow (n := 3) (Nat.or_lt_two_pow (n := 3) a b) c
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (unpackSrc4 m).2.2.1.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ k)))]

theorem extractSrcD_eq (m : Fin 65536) : extractSrcD m.val = (unpackSrc4 m).2.2.2.val := by
  unfold extractSrcD unpackSrc4 bit16
  simp only [Nat.and_one_is_mod]
  change (m.val >>> 15) % 2 = (((m.val >>> 15) % 2) == 1).toNat
  have hlt : (m.val >>> 15) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases ((m.val >>> 15) % 2) <;> rfl

/-! ### Bridges to `factorWeightTgt`, `factorWeightSrc`, `bern16`, and `τ`-invariance -/

private theorem foldl_range_eq_sum {N : ℕ} (g : ℕ → ℕ) :
    (List.range N).foldl (fun acc i ↦ acc + g i) 0 = ∑ i : Fin N, g i.val := by
  have haux : ∀ (l : List ℕ) (init : ℕ), l.foldl (fun acc i ↦ acc + g i) init = init + (l.map g).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [haux, zero_add]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Fin.sum_univ_castSucc, ih]; simp

theorem field4Int_valid {f : Field4Int} (h : checkField4Int f = true) :
    (∀ a, 0 ≤ fieldWA f a) ∧ (∑ a, fieldWA f a = 1) ∧
    (∀ b, 0 ≤ fieldWB f b) ∧ (∑ b, fieldWB f b = 1) ∧
    (∀ c, 0 ≤ fieldWC f c) ∧ (∑ c, fieldWC f c = 1) ∧
    (∀ d, 0 ≤ fieldWD f d) ∧ (∑ d, fieldWD f d = 1) ∧
    (∀ a < 512, f.wA.get a = f.wA.get (tau9 a)) ∧
    (∀ b < 8, f.wB.get b = f.wC.get b) := by
  unfold checkField4Int at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hsymA⟩, hsymBC⟩ := h
  rw [foldl_range_eq_sum] at hA hB hC
  refine ⟨fun _ ↦ by unfold fieldWA; positivity, ?_,
          fun _ ↦ by unfold fieldWB; positivity, ?_,
          fun _ ↦ by unfold fieldWC; positivity, ?_,
          fun _ ↦ by unfold fieldWD; positivity, ?_,
          fun a ha ↦ hsymA a ha, fun b hb ↦ hsymBC b hb⟩
  · unfold fieldWA; rw [← Finset.sum_div]
    have : (∑ a : Fin 512, (f.wA.get a.val : ℝ)) = ((2 * Q_FIELD : ℕ) : ℝ) := by exact_mod_cast hA
    rw [this, div_self (by norm_num [Q_FIELD])]
  · unfold fieldWB; rw [← Finset.sum_div]
    have : (∑ b : Fin 8, (f.wB.get b.val : ℝ)) = (Q_FIELD : ℝ) := by exact_mod_cast hB
    rw [this, div_self (by norm_num [Q_FIELD])]
  · unfold fieldWC; rw [← Finset.sum_div]
    have : (∑ c : Fin 8, (f.wC.get c.val : ℝ)) = (Q_FIELD : ℝ) := by exact_mod_cast hC
    rw [this, div_self (by norm_num [Q_FIELD])]
  · unfold fieldWD; rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, beq_self_eq_true,
      ↓reduceIte, Nat.one_ne_zero, beq_iff_eq, ← add_div]
    have : (f.wD0 : ℝ) + (f.wD1 : ℝ) = (Q_FIELD : ℝ) := by exact_mod_cast hD
    rw [this, div_self (by norm_num [Q_FIELD])]

theorem fieldTgtInt_eq_factorWeightTgt (f : Field4Int) (scale D : ℕ)
    (hD : D = scale * D_FIELD) (hscale : 0 < scale) (m : Fin 65536) :
    factorWeightTgt (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f) m =
      (fieldTgtInt f scale m.val : ℝ) / (D : ℝ) := by
  unfold factorWeightTgt fieldTgtInt fieldWA fieldWB fieldWC fieldWD
  rw [extractTgtA_eq m, extractTgtB_eq m, extractTgtC_eq m, extractTgtD_eq m, hD]
  have hs : (scale : ℝ) ≠ 0 := by positivity
  have hQ : (Q_FIELD : ℝ) ≠ 0 := by norm_num [Q_FIELD]
  have hDF : ((scale * D_FIELD : ℕ) : ℝ) =
      (scale : ℝ) * ((2 * Q_FIELD : ℕ) : ℝ) * (Q_FIELD : ℝ) * (Q_FIELD : ℝ) * (Q_FIELD : ℝ) := by
    push_cast; norm_num [D_FIELD, Q_FIELD]; ring
  rw [hDF]
  push_cast
  field_simp

theorem fieldSrcInt_eq_factorWeightSrc (f : Field4Int) (scale D : ℕ)
    (hD : D = scale * D_FIELD) (hscale : 0 < scale) (m : Fin 65536) :
    factorWeightSrc (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f) m =
      (fieldSrcInt f scale m.val : ℝ) / (D : ℝ) := by
  unfold factorWeightSrc fieldSrcInt fieldWA fieldWB fieldWC fieldWD
  rw [extractSrcA_eq m, extractSrcB_eq m, extractSrcC_eq m, extractSrcD_eq m, hD]
  have hs : (scale : ℝ) ≠ 0 := by positivity
  have hQ : (Q_FIELD : ℝ) ≠ 0 := by norm_num [Q_FIELD]
  have hDF : ((scale * D_FIELD : ℕ) : ℝ) =
      (scale : ℝ) * ((2 * Q_FIELD : ℕ) : ℝ) * (Q_FIELD : ℝ) * (Q_FIELD : ℝ) * (Q_FIELD : ℝ) := by
    push_cast; norm_num [D_FIELD, Q_FIELD]; ring
  rw [hDF]
  push_cast
  field_simp

theorem fieldTgtInt_sum {f : Field4Int} (hf : checkField4Int f = true) (scale D : ℕ)
    (hD : D = scale * D_FIELD) (hscale : 0 < scale) :
    (∑ m : Fin 65536, fieldTgtInt f scale m.val) = D := by
  have ⟨_, hAs, _, hBs, _, hCs, _, hDs, _, _⟩ := field4Int_valid hf
  have hsum_real : ∑ m : Fin 65536,
      factorWeightTgt (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f) m = 1 := by
    let eT : Fin 65536 ≃ Factor4 := ⟨unpackTgt4, packTgt4, packTgt4_unpackTgt4, unpackTgt4_packTgt4⟩
    let wF : Factor4 → ℝ := fun x ↦ fieldWA f x.1 * fieldWB f x.2.1 * fieldWC f x.2.2.1 * fieldWD f x.2.2.2
    have h1 : ∑ m : Fin 65536, factorWeightTgt (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f) m =
        ∑ x : Factor4, wF x := by
      simpa [eT, factorWeightTgt, wF] using Equiv.sum_comp eT wF
    rw [h1]
    simp only [wF, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hDs, mul_one, ← Finset.mul_sum, hCs, mul_one,
      ← Finset.mul_sum, hBs, mul_one, hAs]
  simp_rw [fieldTgtInt_eq_factorWeightTgt f scale D hD hscale, ← Finset.sum_div] at hsum_real
  have hDpos : (0 : ℝ) < (D : ℝ) := by rw [hD]; norm_num [D_FIELD]; positivity
  have hreal : (∑ m : Fin 65536, (fieldTgtInt f scale m.val : ℝ)) = (D : ℝ) :=
    (div_eq_one_iff_eq hDpos.ne').mp hsum_real
  exact_mod_cast hreal

theorem fieldSrcInt_sum {f : Field4Int} (hf : checkField4Int f = true) (scale D : ℕ)
    (hD : D = scale * D_FIELD) (hscale : 0 < scale) :
    (∑ m : Fin 65536, fieldSrcInt f scale m.val) = D := by
  have ⟨_, hAs, _, hBs, _, hCs, _, hDs, _, _⟩ := field4Int_valid hf
  have hsum_real : ∑ m : Fin 65536,
      factorWeightSrc (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f) m = 1 := by
    let eS : Fin 65536 ≃ Factor4 := ⟨unpackSrc4, packSrc4, packSrc4_unpackSrc4, unpackSrc4_packSrc4⟩
    let wF : Factor4 → ℝ := fun x ↦ fieldWA f x.1 * fieldWB f x.2.1 * fieldWC f x.2.2.1 * fieldWD f x.2.2.2
    have h1 : ∑ m : Fin 65536, factorWeightSrc (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f) m =
        ∑ x : Factor4, wF x := by
      simpa [eS, factorWeightSrc, wF] using Equiv.sum_comp eS wF
    rw [h1]
    simp only [wF, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hDs, mul_one, ← Finset.mul_sum, hCs, mul_one,
      ← Finset.mul_sum, hBs, mul_one, hAs]
  simp_rw [fieldSrcInt_eq_factorWeightSrc f scale D hD hscale, ← Finset.sum_div] at hsum_real
  have hDpos : (0 : ℝ) < (D : ℝ) := by rw [hD]; norm_num [D_FIELD]; positivity
  have hreal : (∑ m : Fin 65536, (fieldSrcInt f scale m.val : ℝ)) = (D : ℝ) :=
    (div_eq_one_iff_eq hDpos.ne').mp hsum_real
  exact_mod_cast hreal

private theorem extractTgt_tau (m : Fin 65536) :
    extractTgtA (tauFin m).val = tau9 (extractTgtA m.val) ∧
    extractTgtB (tauFin m).val = extractTgtC m.val ∧
    extractTgtC (tauFin m).val = extractTgtB m.val ∧
    extractTgtD (tauFin m).val = extractTgtD m.val := by
  have htb : ∀ x k, (((x >>> k) &&& 1) == 1) = x.testBit k := fun x k ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    cases (x / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
  have htf : ∀ k < 16, (tauFin m).val.testBit k = m.val.testBit ((k % 4) * 4 + k / 4) := fun k hk ↦ by
    have := bit16_tauFin m ⟨k, hk⟩; unfold bit16 tauIdx at this; rw [htb, htb] at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 9
    · unfold extractTgtA tau9
      interval_cases k <;>
        (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
         simp [htf, Nat.testBit_eq_decide_div_mod_eq])
    · have hL : extractTgtA (tauFin m).val < 2 ^ 9 := by rw [extractTgtA_eq]; exact (unpackTgt4 _).1.isLt
      have hR : tau9 (extractTgtA m.val) < 2 ^ 9 := by
        unfold tau9
        have h1 : extractTgtA m.val &&& 0x111 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
        have h2 : (extractTgtA m.val &&& 0x002) <<< 2 < 512 := by have : extractTgtA m.val &&& 0x002 ≤ 2 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
        have h3 : (extractTgtA m.val &&& 0x004) <<< 4 < 512 := by have : extractTgtA m.val &&& 0x004 ≤ 4 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
        have h4 : (extractTgtA m.val &&& 0x020) <<< 2 < 512 := by have : extractTgtA m.val &&& 0x020 ≤ 32 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
        have h5 : (extractTgtA m.val &&& 0x008) >>> 2 < 512 := by have : extractTgtA m.val &&& 0x008 ≤ 8 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
        have h6 : (extractTgtA m.val &&& 0x040) >>> 4 < 512 := by have : extractTgtA m.val &&& 0x040 ≤ 64 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
        have h7 : (extractTgtA m.val &&& 0x080) >>> 2 < 512 := by have : extractTgtA m.val &&& 0x080 ≤ 128 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
        exact Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) h1 (Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) h2 h3) h4))
          (Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) h5 h6) h7)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))]
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 3
    · unfold extractTgtB extractTgtC
      interval_cases k <;>
        (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
         simp [htf, Nat.testBit_eq_decide_div_mod_eq])
    · have hL : extractTgtB (tauFin m).val < 2 ^ 3 := by rw [extractTgtB_eq]; exact (unpackTgt4 _).2.1.isLt
      have hR : extractTgtC m.val < 2 ^ 3 := by rw [extractTgtC_eq]; exact (unpackTgt4 _).2.2.1.isLt
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))]
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 3
    · unfold extractTgtB extractTgtC
      interval_cases k <;>
        (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
         simp [htf, Nat.testBit_eq_decide_div_mod_eq])
    · have hL : extractTgtC (tauFin m).val < 2 ^ 3 := by rw [extractTgtC_eq]; exact (unpackTgt4 _).2.2.1.isLt
      have hR : extractTgtB m.val < 2 ^ 3 := by rw [extractTgtB_eq]; exact (unpackTgt4 _).2.1.isLt
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))]
  · unfold extractTgtD
    have h0 := htf 0 (by omega)
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hmod : ∀ x, x % 2 = (x.testBit 0).toNat := fun x ↦ by
      rw [Nat.testBit_zero]; have : x % 2 < 2 := Nat.mod_lt _ (by omega); interval_cases (x % 2) <;> rfl
    rw [hmod, hmod, h0]

private theorem extractSrc_tau (m : Fin 65536) :
    extractSrcA (tauFin m).val = tau9 (extractSrcA m.val) ∧
    extractSrcB (tauFin m).val = extractSrcC m.val ∧
    extractSrcC (tauFin m).val = extractSrcB m.val ∧
    extractSrcD (tauFin m).val = extractSrcD m.val := by
  have htb : ∀ x k, (((x >>> k) &&& 1) == 1) = x.testBit k := fun x k ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    cases (x / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
  have htf : ∀ k < 16, (tauFin m).val.testBit k = m.val.testBit ((k % 4) * 4 + k / 4) := fun k hk ↦ by
    have := bit16_tauFin m ⟨k, hk⟩; unfold bit16 tauIdx at this; rw [htb, htb] at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 9
    · unfold extractSrcA tau9
      interval_cases k <;>
        (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
         simp [htf, Nat.testBit_eq_decide_div_mod_eq])
    · have hL : extractSrcA (tauFin m).val < 2 ^ 9 := by rw [extractSrcA_eq]; exact (unpackSrc4 _).1.isLt
      have hR : tau9 (extractSrcA m.val) < 2 ^ 9 := by
        unfold tau9
        have h1 : extractSrcA m.val &&& 0x111 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
        have h2 : (extractSrcA m.val &&& 0x002) <<< 2 < 512 := by have : extractSrcA m.val &&& 0x002 ≤ 2 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
        have h3 : (extractSrcA m.val &&& 0x004) <<< 4 < 512 := by have : extractSrcA m.val &&& 0x004 ≤ 4 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
        have h4 : (extractSrcA m.val &&& 0x020) <<< 2 < 512 := by have : extractSrcA m.val &&& 0x020 ≤ 32 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
        have h5 : (extractSrcA m.val &&& 0x008) >>> 2 < 512 := by have : extractSrcA m.val &&& 0x008 ≤ 8 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
        have h6 : (extractSrcA m.val &&& 0x040) >>> 4 < 512 := by have : extractSrcA m.val &&& 0x040 ≤ 64 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
        have h7 : (extractSrcA m.val &&& 0x080) >>> 2 < 512 := by have : extractSrcA m.val &&& 0x080 ≤ 128 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
        exact Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) h1 (Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) h2 h3) h4))
          (Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) h5 h6) h7)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))]
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 3
    · unfold extractSrcB extractSrcC
      interval_cases k <;>
        (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
         simp [htf, Nat.testBit_eq_decide_div_mod_eq])
    · have hL : extractSrcB (tauFin m).val < 2 ^ 3 := by rw [extractSrcB_eq]; exact (unpackSrc4 _).2.1.isLt
      have hR : extractSrcC m.val < 2 ^ 3 := by rw [extractSrcC_eq]; exact (unpackSrc4 _).2.2.1.isLt
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))]
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 3
    · unfold extractSrcB extractSrcC
      interval_cases k <;>
        (simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
         simp [htf, Nat.testBit_eq_decide_div_mod_eq])
    · have hL : extractSrcC (tauFin m).val < 2 ^ 3 := by rw [extractSrcC_eq]; exact (unpackSrc4 _).2.2.1.isLt
      have hR : extractSrcB m.val < 2 ^ 3 := by rw [extractSrcB_eq]; exact (unpackSrc4 _).2.1.isLt
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))]
  · unfold extractSrcD
    have h15 := htf 15 (by omega)
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hmod : ∀ x, (x >>> 15) % 2 = (x.testBit 15).toNat := fun x ↦ by
      rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      have : (x / 2 ^ 15) % 2 < 2 := Nat.mod_lt _ (by omega); interval_cases ((x / 2 ^ 15) % 2) <;> rfl
    rw [hmod, hmod, h15]

theorem fieldTgtInt_tau {f : Field4Int} (hf : checkField4Int f = true) (scale : ℕ) (m : Fin 65536) :
    fieldTgtInt f scale (tauFin m).val = fieldTgtInt f scale m.val := by
  have ⟨_, _, _, _, _, _, _, _, hsymA, hsymBC⟩ := field4Int_valid hf
  have ⟨hA, hB, hC, hD⟩ := extractTgt_tau m
  unfold fieldTgtInt
  rw [hA, hB, hC, hD]
  have ha_lt : extractTgtA m.val < 512 := by rw [extractTgtA_eq]; exact (unpackTgt4 m).1.isLt
  have hb_lt : extractTgtB m.val < 8 := by rw [extractTgtB_eq]; exact (unpackTgt4 m).2.1.isLt
  have hc_lt : extractTgtC m.val < 8 := by rw [extractTgtC_eq]; exact (unpackTgt4 m).2.2.1.isLt
  rw [← hsymA _ ha_lt, hsymBC _ hc_lt, ← hsymBC _ hb_lt]
  ring

theorem fieldSrcInt_tau {f : Field4Int} (hf : checkField4Int f = true) (scale : ℕ) (m : Fin 65536) :
    fieldSrcInt f scale (tauFin m).val = fieldSrcInt f scale m.val := by
  have ⟨_, _, _, _, _, _, _, _, hsymA, hsymBC⟩ := field4Int_valid hf
  have ⟨hA, hB, hC, hD⟩ := extractSrc_tau m
  unfold fieldSrcInt
  rw [hA, hB, hC, hD]
  have ha_lt : extractSrcA m.val < 512 := by rw [extractSrcA_eq]; exact (unpackSrc4 m).1.isLt
  have hb_lt : extractSrcB m.val < 8 := by rw [extractSrcB_eq]; exact (unpackSrc4 m).2.1.isLt
  have hc_lt : extractSrcC m.val < 8 := by rw [extractSrcC_eq]; exact (unpackSrc4 m).2.2.1.isLt
  rw [← hsymA _ ha_lt, hsymBC _ hc_lt, ← hsymBC _ hb_lt]
  ring

/-! ### Fast integer Bernoulli(num / den) weight on 4×4 tiles -/

/-- Fast bitwise popcount of the low 16 bits of `m`. -/
def pop16Fast (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) +
  ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1) + ((m >>> 10) &&& 1) + ((m >>> 11) &&& 1) +
  ((m >>> 12) &&& 1) + ((m >>> 13) &&& 1) + ((m >>> 14) &&& 1) + ((m >>> 15) &&& 1)

theorem pop16Fast_eq_pop16 (m : Fin 65536) : pop16Fast m.val = pop16 m := by
  unfold pop16Fast pop16
  have hbit : ∀ k : ℕ, (((m.val >>> k) &&& 1) == 1).toNat = ((m.val >>> k) &&& 1) := fun k ↦ by
    rw [Nat.and_one_is_mod]
    have : (m.val >>> k) % 2 < 2 := Nat.mod_lt _ (by omega); interval_cases ((m.val >>> k) % 2) <;> rfl
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Fin.val_zero, Fin.val_succ, Nat.reduceAdd, bit16, hbit, Nat.shiftRight_zero]
  omega

/-- Scaled integer Bernoulli weight `scale * num^k * (den - num)^(16 - k)`. -/
def bern16Int (num den scale : ℕ) (m : ℕ) : ℕ :=
  let k := pop16Fast m
  scale * (num ^ k * (den - num) ^ (16 - k))

theorem bern16Int_eq_bern16 (num den scale D : ℕ)
    (hle : num ≤ den) (hden : 0 < den) (hscale : 0 < scale) (hD : D = scale * den ^ 16)
    (m : Fin 65536) :
    bern16 ((num : ℝ) / (den : ℝ)) m = (bern16Int num den scale m.val : ℝ) / (D : ℝ) := by
  unfold bern16 bern16Int
  rw [pop16Fast_eq_pop16 m, hD]
  have hpop_le : pop16 m ≤ 16 := by
    calc pop16 m = ∑ i : Fin 16, (bit16 m i).toNat := rfl
      _ ≤ ∑ _i : Fin 16, 1 := Finset.sum_le_sum fun i _ ↦ by cases bit16 m i <;> simp
      _ = 16 := by simp
  have hd : (den : ℝ) ≠ 0 := by positivity
  have hs : (scale : ℝ) ≠ 0 := by positivity
  have hsub : ((den - num : ℕ) : ℝ) = (den : ℝ) - (num : ℝ) := Nat.cast_sub hle
  push_cast
  rw [hsub, div_pow, show (1 : ℝ) - (num : ℝ) / (den : ℝ) = ((den : ℝ) - (num : ℝ)) / (den : ℝ) by field_simp,
      div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hpop_le]
  field_simp

theorem bern16Int_sum (num den scale D : ℕ)
    (hle : num ≤ den) (hden : 0 < den) (hscale : 0 < scale) (hD : D = scale * den ^ 16) :
    (∑ m : Fin 65536, bern16Int num den scale m.val) = D := by
  have hs := sum_bern16 ((num : ℝ) / (den : ℝ))
  simp_rw [bern16Int_eq_bern16 num den scale D hle hden hscale hD, ← Finset.sum_div] at hs
  have hDpos : (0 : ℝ) < (D : ℝ) := by rw [hD]; positivity
  have hreal : (∑ m : Fin 65536, (bern16Int num den scale m.val : ℝ)) = (D : ℝ) :=
    (div_eq_one_iff_eq hDpos.ne').mp hs
  exact_mod_cast hreal

theorem bern16Int_tau (num den scale : ℕ) (m : Fin 65536) :
    bern16Int num den scale (tauFin m).val = bern16Int num den scale m.val := by
  unfold bern16Int
  rw [pop16Fast_eq_pop16 (tauFin m), pop16Fast_eq_pop16 m]
  have hpop : pop16 (tauFin m) = pop16 m := by
    unfold pop16
    let e : Fin 16 ≃ Fin 16 := ⟨tauIdx, tauIdx, tauIdx_invol, tauIdx_invol⟩
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro i _
    simp [e, bit16_tauFin, tauIdx_invol]
  rw [hpop]

end SquareSite.Upper.FieldWeights
