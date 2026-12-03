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


/-! ### Packed-`Nat` O(1) kernel-accelerated field & Bernoulli weights -/

/-- Packed `Field4Int` storing `wA` (512 × 32-bit), `wB` (8 × 32-bit), `wC` (8 × 32-bit)
as single `Nat` words for GMP-accelerated kernel lookup without `Tree512`/`N8` matching. -/
structure Field4Packed where
  wA : ℕ
  wB : ℕ
  wC : ℕ
  wD0 : ℕ
  wD1 : ℕ

/-- Extract 32-bit entry `i` from a packed `Nat` table using kernel `Nat` primitives. -/
@[inline] def getPacked32 (w i : ℕ) : ℕ :=
  Nat.mod (Nat.div w (Nat.pow 2 (Nat.mul 32 i))) 4294967296

/-- Kernel-primitive arithmetic extractors for target (`T_r`) orientation. -/
@[inline] def extractTgtAFast (m : ℕ) : ℕ :=
  Nat.add (Nat.mod (Nat.div m 32) 8)
    (Nat.add (Nat.mul 8 (Nat.mod (Nat.div m 512) 8))
      (Nat.mul 64 (Nat.mod (Nat.div m 8192) 8)))

@[inline] def extractTgtBFast (m : ℕ) : ℕ :=
  Nat.mod (Nat.div m 2) 8

@[inline] def extractTgtCFast (m : ℕ) : ℕ :=
  Nat.add (Nat.mod (Nat.div m 16) 2)
    (Nat.add (Nat.mul 2 (Nat.mod (Nat.div m 256) 2))
      (Nat.mul 4 (Nat.mod (Nat.div m 4096) 2)))

@[inline] def extractTgtDFast (m : ℕ) : ℕ :=
  Nat.mod m 2

/-- Kernel-primitive arithmetic extractors for source (`T_{r+1}`) orientation. -/
@[inline] def extractSrcAFast (m : ℕ) : ℕ :=
  Nat.add (Nat.mod m 8)
    (Nat.add (Nat.mul 8 (Nat.mod (Nat.div m 16) 8))
      (Nat.mul 64 (Nat.mod (Nat.div m 256) 8)))

@[inline] def extractSrcBFast (m : ℕ) : ℕ :=
  Nat.mod (Nat.div m 4096) 8

@[inline] def extractSrcCFast (m : ℕ) : ℕ :=
  Nat.add (Nat.mod (Nat.div m 8) 2)
    (Nat.add (Nat.mul 2 (Nat.mod (Nat.div m 128) 2))
      (Nat.mul 4 (Nat.mod (Nat.div m 2048) 2)))

@[inline] def extractSrcDFast (m : ℕ) : ℕ :=
  Nat.mod (Nat.div m 32768) 2

/-- Fast GMP-accelerated target (`T_r`) integer weight. -/
def fieldTgtPacked (f : Field4Packed) (scale m : ℕ) : ℕ :=
  let wa := getPacked32 f.wA (extractTgtAFast m)
  let wb := getPacked32 f.wB (extractTgtBFast m)
  let wc := getPacked32 f.wC (extractTgtCFast m)
  let wd := if Nat.beq (extractTgtDFast m) 0 then f.wD0 else f.wD1
  Nat.mul scale (Nat.mul (Nat.mul (Nat.mul wa wb) wc) wd)

/-- Fast GMP-accelerated source (`T_{r+1}`) integer weight. -/
def fieldSrcPacked (f : Field4Packed) (scale m : ℕ) : ℕ :=
  let wa := getPacked32 f.wA (extractSrcAFast m)
  let wb := getPacked32 f.wB (extractSrcBFast m)
  let wc := getPacked32 f.wC (extractSrcCFast m)
  let wd := if Nat.beq (extractSrcDFast m) 0 then f.wD0 else f.wD1
  Nat.mul scale (Nat.mul (Nat.mul (Nat.mul wa wb) wc) wd)

/-- Kernel-computable check that `p : Field4Packed` matches `f : Field4Int` entry-for-entry. -/
def checkPackedEq (f : Field4Int) (p : Field4Packed) : Bool :=
  (List.range 512).all (fun a ↦ Nat.beq (getPacked32 p.wA a) (f.wA.get a)) &&
  (List.range 8).all (fun b ↦ Nat.beq (getPacked32 p.wB b) (f.wB.get b)) &&
  (List.range 8).all (fun c ↦ Nat.beq (getPacked32 p.wC c) (f.wC.get c)) &&
  Nat.beq p.wD0 f.wD0 && Nat.beq p.wD1 f.wD1

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem or_disjoint_3bit (x y z : ℕ) (hx : x < 8) (hy : y < 8) (hz : z < 8) :
    x ||| (y <<< 3) ||| (z <<< 6) = x + 8 * y + 64 * z := by
  have h : ∀ a < 8, ∀ b < 8, ∀ c < 8, a ||| (b <<< 3) ||| (c <<< 6) = a + 8 * b + 64 * c := by
    decide
  exact h x hx y hy z hz

private theorem or_disjoint_1bit (x y z : ℕ) (hx : x < 2) (hy : y < 2) (hz : z < 2) :
    x ||| (y <<< 1) ||| (z <<< 2) = x + 2 * y + 4 * z := by
  have h : ∀ a < 2, ∀ b < 2, ∀ c < 2, a ||| (b <<< 1) ||| (c <<< 2) = a + 2 * b + 4 * c := by
    decide
  exact h x hx y hy z hz

theorem extractTgtAFast_eq (m : ℕ) : extractTgtAFast m = extractTgtA m := by
  unfold extractTgtAFast extractTgtA
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 3]
  norm_num
  have h1 := or_disjoint_3bit (m / 32 % 8) (m / 512 % 8) (m / 8192 % 8)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  omega

theorem extractTgtBFast_eq (m : ℕ) : extractTgtBFast m = extractTgtB m := by
  unfold extractTgtBFast extractTgtB
  simp only [nat_div_eq, nat_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 3]

theorem extractTgtCFast_eq (m : ℕ) : extractTgtCFast m = extractTgtC m := by
  unfold extractTgtCFast extractTgtC
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq,
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  norm_num
  have h1 := or_disjoint_1bit (m / 16 % 2) (m / 256 % 2) (m / 4096 % 2)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  omega

theorem extractTgtDFast_eq (m : ℕ) : extractTgtDFast m = extractTgtD m := by
  unfold extractTgtDFast extractTgtD
  rw [nat_mod_eq, Nat.and_one_is_mod]

theorem extractSrcAFast_eq (m : ℕ) : extractSrcAFast m = extractSrcA m := by
  unfold extractSrcAFast extractSrcA
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 3]
  norm_num
  have h1 := or_disjoint_3bit (m % 8) (m / 16 % 8) (m / 256 % 8)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  omega

theorem extractSrcBFast_eq (m : ℕ) : extractSrcBFast m = extractSrcB m := by
  unfold extractSrcBFast extractSrcB
  simp only [nat_div_eq, nat_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 3]

theorem extractSrcCFast_eq (m : ℕ) : extractSrcCFast m = extractSrcC m := by
  unfold extractSrcCFast extractSrcC
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq,
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  norm_num
  have h1 := or_disjoint_1bit (m / 8 % 2) (m / 128 % 2) (m / 2048 % 2)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  omega

theorem extractSrcDFast_eq (m : ℕ) : extractSrcDFast m = extractSrcD m := by
  unfold extractSrcDFast extractSrcD
  simp only [nat_div_eq, nat_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private theorem checkPackedEq_spec {f : Field4Int} {p : Field4Packed} (h : checkPackedEq f p = true) :
    (∀ a < 512, getPacked32 p.wA a = f.wA.get a) ∧
    (∀ b < 8, getPacked32 p.wB b = f.wB.get b) ∧
    (∀ c < 8, getPacked32 p.wC c = f.wC.get c) ∧
    p.wD0 = f.wD0 ∧ p.wD1 = f.wD1 := by
  unfold checkPackedEq at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h
  exact ⟨fun a ha ↦ h.1.1.1.1 a ha, fun b hb ↦ h.1.1.1.2 b hb,
    fun c hc ↦ h.1.1.2 c hc, h.1.2, h.2⟩

theorem fieldTgtPacked_eq {f : Field4Int} {p : Field4Packed} (h : checkPackedEq f p = true)
    (scale m : ℕ) : fieldTgtPacked p scale m = fieldTgtInt f scale m := by
  obtain ⟨hA, hB, hC, hD0, hD1⟩ := checkPackedEq_spec h
  have ha_lt : extractTgtAFast m < 512 := by
    unfold extractTgtAFast; simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have := Nat.mod_lt (m / 32) (by omega : 0 < 8)
    have := Nat.mod_lt (m / 512) (by omega : 0 < 8)
    have := Nat.mod_lt (m / 8192) (by omega : 0 < 8)
    omega
  have hb_lt : extractTgtBFast m < 8 := by
    unfold extractTgtBFast; simp only [nat_div_eq, nat_mod_eq]; exact Nat.mod_lt _ (by omega)
  have hc_lt : extractTgtCFast m < 8 := by
    unfold extractTgtCFast; simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have := Nat.mod_lt (m / 16) (by omega : 0 < 2)
    have := Nat.mod_lt (m / 256) (by omega : 0 < 2)
    have := Nat.mod_lt (m / 4096) (by omega : 0 < 2)
    omega
  unfold fieldTgtPacked fieldTgtInt
  rw [hA _ ha_lt, hB _ hb_lt, hC _ hc_lt, hD0, hD1,
      extractTgtAFast_eq, extractTgtBFast_eq, extractTgtCFast_eq, extractTgtDFast_eq]
  rfl

theorem fieldSrcPacked_eq {f : Field4Int} {p : Field4Packed} (h : checkPackedEq f p = true)
    (scale m : ℕ) : fieldSrcPacked p scale m = fieldSrcInt f scale m := by
  obtain ⟨hA, hB, hC, hD0, hD1⟩ := checkPackedEq_spec h
  have ha_lt : extractSrcAFast m < 512 := by
    unfold extractSrcAFast; simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have := Nat.mod_lt m (by omega : 0 < 8)
    have := Nat.mod_lt (m / 16) (by omega : 0 < 8)
    have := Nat.mod_lt (m / 256) (by omega : 0 < 8)
    omega
  have hb_lt : extractSrcBFast m < 8 := by
    unfold extractSrcBFast; simp only [nat_div_eq, nat_mod_eq]; exact Nat.mod_lt _ (by omega)
  have hc_lt : extractSrcCFast m < 8 := by
    unfold extractSrcCFast; simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have := Nat.mod_lt (m / 8) (by omega : 0 < 2)
    have := Nat.mod_lt (m / 128) (by omega : 0 < 2)
    have := Nat.mod_lt (m / 2048) (by omega : 0 < 2)
    omega
  unfold fieldSrcPacked fieldSrcInt
  rw [hA _ ha_lt, hB _ hb_lt, hC _ hc_lt, hD0, hD1,
      extractSrcAFast_eq, extractSrcBFast_eq, extractSrcCFast_eq, extractSrcDFast_eq]
  rfl

/-- 256-entry 4-bit packed popcount lookup table for bytes `0..255`. -/
def POP8_PACKED : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

@[inline] def pop8Fast (x : ℕ) : ℕ :=
  Nat.mod (Nat.div POP8_PACKED (Nat.pow 2 (Nat.mul 4 x))) 16

/-- Fast 16-bit popcount via two 8-bit packed table lookups (pure `Nat` primitives). -/
@[inline] def pop16FastDiv (m : ℕ) : ℕ :=
  Nat.add (pop8Fast (Nat.mod m 256)) (pop8Fast (Nat.mod (Nat.div m 256) 256))

private theorem pop8Fast_eq : ∀ x < 256,
    pop8Fast x = (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
      ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) := by
  decide +kernel

theorem pop16FastDiv_eq_pop16Fast (m : ℕ) : pop16FastDiv m = pop16Fast m := by
  unfold pop16FastDiv pop16Fast
  simp only [nat_add_eq, nat_div_eq, nat_mod_eq]
  rw [pop8Fast_eq (m % 256) (Nat.mod_lt _ (by omega)),
      pop8Fast_eq ((m / 256) % 256) (Nat.mod_lt _ (by omega))]
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  norm_num
  have hlo : ∀ k < 8, (m % 256) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
    intro k hk; interval_cases k <;> omega
  have hhi : ∀ k < 8, ((m / 256) % 256) / 2 ^ k % 2 = m / (256 * 2 ^ k) % 2 := by
    intro k hk; interval_cases k <;> omega
  have h0 := hlo 0 (by omega); have h1 := hlo 1 (by omega); have h2 := hlo 2 (by omega); have h3 := hlo 3 (by omega)
  have h4 := hlo 4 (by omega); have h5 := hlo 5 (by omega); have h6 := hlo 6 (by omega); have h7 := hlo 7 (by omega)
  have g0 := hhi 0 (by omega); have g1 := hhi 1 (by omega); have g2 := hhi 2 (by omega); have g3 := hhi 3 (by omega)
  have g4 := hhi 4 (by omega); have g5 := hhi 5 (by omega); have g6 := hhi 6 (by omega); have g7 := hhi 7 (by omega)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7
  omega

/-- Precomputed 17-entry packed-`Nat` lookup table for `bern16Int num den scale`. -/
def bern16Packed (tbl entryBits entryMod : ℕ) (m : ℕ) : ℕ :=
  let k := pop16FastDiv m
  Nat.mod (Nat.div tbl (Nat.pow 2 (Nat.mul entryBits k))) entryMod

/-- Kernel-computable check that `tbl` stores `scale * num^k * (den - num)^(16 - k)` for `k = 0..16`. -/
def checkBern16Packed (num den scale tbl entryBits entryMod : ℕ) : Bool :=
  (List.range 17).all fun k ↦
    Nat.beq (Nat.mod (Nat.div tbl (Nat.pow 2 (Nat.mul entryBits k))) entryMod)
      (scale * (num ^ k * (den - num) ^ (16 - k)))

theorem bern16Packed_eq_bern16Int {num den scale tbl entryBits entryMod : ℕ}
    (h : checkBern16Packed num den scale tbl entryBits entryMod = true) (m : ℕ) :
    bern16Packed tbl entryBits entryMod m = bern16Int num den scale m := by
  unfold checkBern16Packed at h
  simp only [List.all_eq_true, List.mem_range, Nat.beq_eq] at h
  unfold bern16Packed bern16Int
  rw [pop16FastDiv_eq_pop16Fast m]
  have hk : pop16Fast m < 17 := by
    unfold pop16Fast
    simp only [Nat.and_one_is_mod]
    have hlt : ∀ x, x % 2 ≤ 1 := fun x ↦ by omega
    have := hlt m; have := hlt (m >>> 1); have := hlt (m >>> 2); have := hlt (m >>> 3)
    have := hlt (m >>> 4); have := hlt (m >>> 5); have := hlt (m >>> 6); have := hlt (m >>> 7)
    have := hlt (m >>> 8); have := hlt (m >>> 9); have := hlt (m >>> 10); have := hlt (m >>> 11)
    have := hlt (m >>> 12); have := hlt (m >>> 13); have := hlt (m >>> 14); have := hlt (m >>> 15)
    omega
  exact h (pop16Fast m) hk

end SquareSite.Upper.FieldWeights
