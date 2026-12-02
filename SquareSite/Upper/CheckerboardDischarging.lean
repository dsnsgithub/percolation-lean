module

public import SquareSite.Upper.DiagonalStrip
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Sharp local discharging and parabolic monotonicity on `D_{n,m}`

Implements Russo's formula on `DVert n m`, the three disjoint single-site neighbor-closing
inequalities under horizontal reflection symmetry `dRefl`, and integration along the parabolic
characteristic curve `p_A * p_B * (2 - p_B) = const`:
  `stripCrossProb n m 1 (1 - √(1 - u²(2 - u))) ≤ stripCrossProb n m u u`.
-/

public section

open Classical BigOperators Set

namespace SquareSite.Upper.Checkerboard

/-! ### Finite product measure and crossing probability on `DVert n m` -/

/-- The `Finset` of all `A`-vertices in `DVert n m`. -/
@[expose] noncomputable def Averts (n m : ℕ) : Finset (DVert n m) :=
  Finset.univ.filter (fun v ↦ isA v = true)

/-- The `Finset` of all `B`-vertices in `DVert n m`. -/
@[expose] noncomputable def Bverts (n m : ℕ) : Finset (DVert n m) :=
  Finset.univ.filter (fun v ↦ isA v = false)

/-- Single-site weight at vertex `v` in `ω` under checkerboard parameters `(pA, pB)`. -/
@[expose] def siteWeight {n m : ℕ} (pA pB : ℝ) (ω : DVert n m → Bool) (v : DVert n m) : ℝ :=
  if isA v then (if ω v then pA else 1 - pA) else (if ω v then pB else 1 - pB)

/-- Exact product probability weight of configuration `ω` on `DVert n m`. -/
@[expose] def stripWeight {n m : ℕ} (pA pB : ℝ) (ω : DVert n m → Bool) : ℝ :=
  ∏ v : DVert n m, siteWeight pA pB ω v

/-- Product weight omitting vertex `v`. -/
def stripWeightWithout {n m : ℕ} (v : DVert n m) (pA pB : ℝ) (ω : DVert n m → Bool) : ℝ :=
  ∏ u ∈ Finset.univ.erase v, siteWeight pA pB ω u

/-- Probability of an event `E` on `DVert n m`. -/
@[expose] noncomputable def stripProb (n m : ℕ) (pA pB : ℝ) (E : (DVert n m → Bool) → Prop) : ℝ :=
  ∑ ω : DVert n m → Bool, if E ω then stripWeight pA pB ω else 0

/-- Left-to-right crossing probability `R_{D_{n,m}}(pA, pB)`. -/
@[expose] noncomputable def stripCrossProb (n m : ℕ) (pA pB : ℝ) : ℝ :=
  stripProb n m pA pB hasLR

theorem siteWeight_nonneg {n m : ℕ} {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (ω : DVert n m → Bool) (v : DVert n m) : 0 ≤ siteWeight pA pB ω v := by
  unfold siteWeight
  split_ifs <;> linarith

theorem stripWeight_nonneg {n m : ℕ} {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (ω : DVert n m → Bool) : 0 ≤ stripWeight pA pB ω :=
  Finset.prod_nonneg fun v _ ↦ siteWeight_nonneg hpA0 hpA1 hpB0 hpB1 ω v

theorem stripWeight_eq_mul_without {n m : ℕ} (v : DVert n m) (pA pB : ℝ) (ω : DVert n m → Bool) :
    stripWeight pA pB ω = siteWeight pA pB ω v * stripWeightWithout v pA pB ω := by
  unfold stripWeight stripWeightWithout
  exact (Finset.mul_prod_erase Finset.univ (siteWeight pA pB ω) (Finset.mem_univ v)).symm

theorem stripWeightWithout_closeSite {n m : ℕ} (v : DVert n m) (pA pB : ℝ) (ω : DVert n m → Bool) :
    stripWeightWithout v pA pB (closeSite ω v) = stripWeightWithout v pA pB ω := by
  unfold stripWeightWithout
  apply Finset.prod_congr rfl
  intro u hu
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  simp [siteWeight, closeSite, huv]

theorem stripWeightWithout_openSite {n m : ℕ} (v : DVert n m) (pA pB : ℝ) (ω : DVert n m → Bool) :
    stripWeightWithout v pA pB (openSite ω v) = stripWeightWithout v pA pB ω := by
  unfold stripWeightWithout
  apply Finset.prod_congr rfl
  intro u hu
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  simp [siteWeight, openSite, huv]

theorem stripWeight_close_B {n m : ℕ} {pA pB : ℝ} (hpB1 : pB ≠ 1) {ω : DVert n m → Bool}
    {b : DVert n m} (hbB : isA b = false) (hbOpen : ω b = true) :
    stripWeight pA pB ω = (pB / (1 - pB)) * stripWeight pA pB (closeSite ω b) := by
  rw [stripWeight_eq_mul_without b, stripWeight_eq_mul_without b, stripWeightWithout_closeSite]
  have h1 : siteWeight pA pB ω b = pB := by simp [siteWeight, hbB, hbOpen]
  have h2 : siteWeight pA pB (closeSite ω b) b = 1 - pB := by simp [siteWeight, hbB, closeSite]
  rw [h1, h2]
  have hne : 1 - pB ≠ 0 := sub_ne_zero.mpr (Ne.symm hpB1)
  field_simp

theorem stripWeight_comp_dRefl {n m : ℕ} (pA pB : ℝ) (ω : DVert n m → Bool) :
    stripWeight pA pB (ω ∘ dRefl) = stripWeight pA pB ω := by
  unfold stripWeight
  refine Fintype.prod_bijective dRefl dRefl_bijective _ _ fun v ↦ ?_
  simp [siteWeight, dRefl_isA]


private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.fun_mul hfs
    have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private theorem hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hx))
  have heq : Real.sqrt = fun y : ℝ ↦ y ^ (1 / 2 : ℝ) := by
    funext y; exact Real.sqrt_eq_rpow y
  rw [heq]
  convert h1 using 1
  have hsq : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  have hrpow : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  field_simp
  exact Real.sqrt_eq_rpow x

/-! ### Finite-graph Russo's formula on `DVert n m` -/

private theorem hasDerivAt_siteWeight_pA {n m : ℕ} (pA pB : ℝ) (ω : DVert n m → Bool) (v : DVert n m) :
    HasDerivAt (fun x ↦ siteWeight x pB ω v)
      (if isA v then (if ω v then 1 else -1) else 0) pA := by
  unfold siteWeight
  by_cases hA : isA v = true
  · simp only [hA, ↓reduceIte]
    cases hω : ω v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa using (hasDerivAt_const pA (1 : ℝ)).fun_sub (hasDerivAt_id pA)
    · simp only [↓reduceIte]
      exact hasDerivAt_id pA
  · simp only [hA]
    exact hasDerivAt_const pA _

private theorem hasDerivAt_siteWeight_pB {n m : ℕ} (pA pB : ℝ) (ω : DVert n m → Bool) (v : DVert n m) :
    HasDerivAt (fun y ↦ siteWeight pA y ω v)
      (if isA v = false then (if ω v then 1 else -1) else 0) pB := by
  unfold siteWeight
  by_cases hA : isA v = true
  · simp only [hA, ↓reduceIte, Bool.true_eq_false]
    exact hasDerivAt_const pB _
  · have hB : isA v = false := Bool.eq_false_iff.mpr hA
    simp only [hB, Bool.false_eq_true, ↓reduceIte]
    cases hω : ω v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa using (hasDerivAt_const pB (1 : ℝ)).fun_sub (hasDerivAt_id pB)
    · simp only [↓reduceIte]
      exact hasDerivAt_id pB

/-- Pairing identity: for any site `v`, the signed sum of `stripWeightWithout v` over `hasLR ω`
equals the sum of `stripWeightWithout v` over configurations where `v` is open pivotal. -/
private theorem signed_sum_eq_piv {n m : ℕ} (pA pB : ℝ) (v : DVert n m) :
    (∑ ω : DVert n m → Bool,
      if hasLR ω then (if ω v then (1 : ℝ) else -1) * stripWeightWithout v pA pB ω else 0) =
    ∑ ω : DVert n m → Bool, if isPiv ω v then stripWeightWithout v pA pB ω else 0 := by
  -- Partition `ω` by `ω v = true` vs `ω v = false`, and reindex the `false` part via `ω ↦ openSite ω v`.
  let fT (ω : DVert n m → Bool) : ℝ :=
    if ω v = true ∧ hasLR ω then stripWeightWithout v pA pB ω else 0
  let fF (ω : DVert n m → Bool) : ℝ :=
    if ω v = false ∧ hasLR ω then stripWeightWithout v pA pB ω else 0
  have hsplit :
      (∑ ω : DVert n m → Bool,
        if hasLR ω then (if ω v then (1 : ℝ) else -1) * stripWeightWithout v pA pB ω else 0) =
      (∑ ω, fT ω) - (∑ ω, fF ω) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    cases hω : ω v <;> by_cases hLR : hasLR ω <;> simp [fT, fF, hω, hLR]
  rw [hsplit]
  -- Bijection `flip v : (DVert n m → Bool) → (DVert n m → Bool)` swapping `ω v`:
  let flip (ω : DVert n m → Bool) : DVert n m → Bool := Function.update ω v (!ω v)
  have hflip_inv : Function.Involutive flip := by
    intro ω; funext x
    by_cases h : x = v
    · subst h; simp [flip]
    · simp [flip, h]
  have hsumF : (∑ ω, fF ω) = ∑ ω, fF (flip ω) :=
    (Fintype.sum_bijective flip hflip_inv.bijective _ _ (fun _ ↦ rfl)).symm
  rw [hsumF, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  cases hω : ω v
  · -- `ω v = false`: `flip ω v = true`, so both `fT ω = 0`, `fF (flip ω) = 0`, and `¬ isPiv ω v`.
    have hfv : flip ω v = true := by simp [flip, hω]
    have hnot : ¬ isPiv ω v := fun hp ↦ by rw [hp.2.1] at hω; cases hω
    simp [fT, fF, hω, hfv, hnot]
  · -- `ω v = true`: `flip ω = closeSite ω v`, `flip ω v = false`, and weights match.
    have hfeq : flip ω = closeSite ω v := by
      funext x; by_cases h : x = v
      · subst h; simp [flip, closeSite, hω]
      · simp [flip, closeSite, h]
    have hfv : flip ω v = false := by simp [flip, hω]
    have hw : stripWeightWithout v pA pB (flip ω) = stripWeightWithout v pA pB ω := by
      rw [hfeq, stripWeightWithout_closeSite]
    by_cases hLR : hasLR ω
    · by_cases hLRc : hasLR (closeSite ω v)
      · have hnot : ¬ isPiv ω v := fun hp ↦ hp.2.2 hLRc
        have hfv' : closeSite ω v v = false := by simp [closeSite]
        simp only [fT, fF, hω, hLR, hfeq, hfv', hLRc, and_self, ↓reduceIte, hnot,
          stripWeightWithout_closeSite, sub_self]
      · have hpiv : isPiv ω v := ⟨hLR, hω, hLRc⟩
        simp only [fT, fF, hω, hLR, hfeq, hLRc, and_false, and_self, ↓reduceIte, hpiv, sub_zero]
    · have hLRc : ¬ hasLR (closeSite ω v) := fun hc ↦ hLR (hasLR_mono (closeSite_le ω v) hc)
      have hnot : ¬ isPiv ω v := fun hp ↦ hLR hp.1
      simp only [fT, fF, hω, hLR, hfeq, hLRc, and_false, ↓reduceIte, hnot, sub_self]

/-- Exact partial derivative of `stripCrossProb` with respect to `pA`. -/
noncomputable def dStrip_dpA (n m : ℕ) (pA pB : ℝ) : ℝ :=
  ∑ a ∈ Averts n m, ∑ ω : DVert n m → Bool, if isPiv ω a then stripWeightWithout a pA pB ω else 0

/-- Exact partial derivative of `stripCrossProb` with respect to `pB`. -/
noncomputable def dStrip_dpB (n m : ℕ) (pA pB : ℝ) : ℝ :=
  ∑ b ∈ Bverts n m, ∑ ω : DVert n m → Bool, if isPiv ω b then stripWeightWithout b pA pB ω else 0

theorem hasDerivAt_stripCrossProb_pA (n m : ℕ) (pA pB : ℝ) :
    HasDerivAt (fun x ↦ stripCrossProb n m x pB) (dStrip_dpA n m pA pB) pA := by
  have h1 : HasDerivAt (fun x ↦ stripCrossProb n m x pB)
      (∑ ω : DVert n m → Bool, if hasLR ω then
        ∑ v : DVert n m, (if isA v then (if ω v then (1 : ℝ) else -1) else 0) *
          stripWeightWithout v pA pB ω
      else 0) pA := by
    unfold stripCrossProb stripProb
    refine HasDerivAt.fun_sum fun ω _ ↦ ?_
    by_cases hLR : hasLR ω
    · simp only [hLR, ↓reduceIte]
      simp only [stripWeight, stripWeightWithout]
      exact hasDerivAt_finset_prod Finset.univ
        (fun v x ↦ siteWeight x pB ω v)
        (fun v ↦ if isA v then (if ω v then (1 : ℝ) else -1) else 0)
        pA (fun v _ ↦ hasDerivAt_siteWeight_pA pA pB ω v)
    · simp only [hLR, ↓reduceIte]
      exact hasDerivAt_const pA 0
  convert h1 using 1
  unfold dStrip_dpA
  calc
    ∑ a ∈ Averts n m, ∑ ω : DVert n m → Bool,
        (if isPiv ω a then stripWeightWithout a pA pB ω else 0)
      = ∑ a ∈ Averts n m, ∑ ω : DVert n m → Bool,
          (if hasLR ω then (if ω a then (1 : ℝ) else -1) * stripWeightWithout a pA pB ω else 0) := by
        apply Finset.sum_congr rfl; intro a _; exact (signed_sum_eq_piv pA pB a).symm
    _ = ∑ ω : DVert n m → Bool, ∑ a ∈ Averts n m,
          (if hasLR ω then (if ω a then (1 : ℝ) else -1) * stripWeightWithout a pA pB ω else 0) :=
        Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hLR : hasLR ω
        · simp only [hLR, ↓reduceIte, Averts, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hA : isA v = true <;> simp [hA]
        · simp [hLR]

theorem hasDerivAt_stripCrossProb_pB (n m : ℕ) (pA pB : ℝ) :
    HasDerivAt (fun y ↦ stripCrossProb n m pA y) (dStrip_dpB n m pA pB) pB := by
  have h1 : HasDerivAt (fun y ↦ stripCrossProb n m pA y)
      (∑ ω : DVert n m → Bool, if hasLR ω then
        ∑ v : DVert n m, (if isA v = false then (if ω v then (1 : ℝ) else -1) else 0) *
          stripWeightWithout v pA pB ω
      else 0) pB := by
    unfold stripCrossProb stripProb
    refine HasDerivAt.fun_sum fun ω _ ↦ ?_
    by_cases hLR : hasLR ω
    · simp only [hLR, ↓reduceIte]
      simp only [stripWeight, stripWeightWithout]
      exact hasDerivAt_finset_prod Finset.univ
        (fun v y ↦ siteWeight pA y ω v)
        (fun v ↦ if isA v = false then (if ω v then (1 : ℝ) else -1) else 0)
        pB (fun v _ ↦ hasDerivAt_siteWeight_pB pA pB ω v)
    · simp only [hLR, ↓reduceIte]
      exact hasDerivAt_const pB 0
  convert h1 using 1
  unfold dStrip_dpB
  calc
    ∑ b ∈ Bverts n m, ∑ ω : DVert n m → Bool,
        (if isPiv ω b then stripWeightWithout b pA pB ω else 0)
      = ∑ b ∈ Bverts n m, ∑ ω : DVert n m → Bool,
          (if hasLR ω then (if ω b then (1 : ℝ) else -1) * stripWeightWithout b pA pB ω else 0) := by
        apply Finset.sum_congr rfl; intro b _; exact (signed_sum_eq_piv pA pB b).symm
    _ = ∑ ω : DVert n m → Bool, ∑ b ∈ Bverts n m,
          (if hasLR ω then (if ω b then (1 : ℝ) else -1) * stripWeightWithout b pA pB ω else 0) :=
        Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hLR : hasLR ω
        · simp only [hLR, ↓reduceIte, Bverts, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hB : isA v = false <;> simp [hB]
        · simp [hLR]

theorem pA_mul_dStrip_dpA (n m : ℕ) (pA pB : ℝ) :
    pA * dStrip_dpA n m pA pB = ∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isPiv ω a) := by
  unfold dStrip_dpA stripProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have haA : isA a = true := (Finset.mem_filter.mp ha).2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : isPiv ω a
  · simp only [hp, ↓reduceIte]
    rw [stripWeight_eq_mul_without a]
    simp [siteWeight, haA, hp.2.1]
  · simp [hp]

theorem pB_mul_dStrip_dpB (n m : ℕ) (pA pB : ℝ) :
    pB * dStrip_dpB n m pA pB = ∑ b ∈ Bverts n m, stripProb n m pA pB (fun ω ↦ isPiv ω b) := by
  unfold dStrip_dpB stripProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hbB : isA b = false := (Finset.mem_filter.mp hb).2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : isPiv ω b
  · simp only [hp, ↓reduceIte]
    rw [stripWeight_eq_mul_without b]
    simp [siteWeight, hbB, hp.2.1]
  · simp [hp]

/-! ### Local type decomposition and reflection symmetry -/

def hasType {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) (i j k : ℕ) : Prop :=
  (Lset ω a).card = i ∧ (Rset ω a).card = j ∧ (Dset ω a).card = k

def AAR_t {n m : ℕ} (i j k : ℕ) (a : DVert n m) (ω : DVert n m → Bool) : Prop :=
  isAAR ω a ∧ hasType ω a i j k

def AAL_t {n m : ℕ} (i j k : ℕ) (a : DVert n m) (ω : DVert n m → Bool) : Prop :=
  isAAL ω a ∧ hasType ω a i j k

def AB_t {n m : ℕ} (i j k : ℕ) (a : DVert n m) (ω : DVert n m → Bool) : Prop :=
  isAB ω a ∧ hasType ω a i j k

/-- Contribution of closing `b ∈ R(ω, a)` from `AAR_t 1 3 0` landing with `|R'| = r'`. -/
noncomputable def MR_split (n m r' : ℕ) (pA pB : ℝ) (a : DVert n m) : ℝ :=
  ∑ ω : DVert n m → Bool,
    if AAR_t 1 3 0 a ω then
      (((Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = r')).card : ℝ) *
        stripWeight pA pB ω
    else 0

/-- Contribution of closing `b ∈ L(ω, a)` from `AAL_t 3 1 0` landing with `|L'| = l'`. -/
noncomputable def ML_split (n m l' : ℕ) (pA pB : ℝ) (a : DVert n m) : ℝ :=
  ∑ ω : DVert n m → Bool,
    if AAL_t 3 1 0 a ω then
      (((Lset ω a).filter (fun b ↦ (Lset (closeSite ω b) a).card = l')).card : ℝ) *
        stripWeight pA pB ω
    else 0

private theorem sum_AAR_eq_sum_AAL (n m i j k : ℕ) (pA pB : ℝ) :
    (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t i j k a)) =
    ∑ a ∈ Averts n m, stripProb n m pA pB (AAL_t j i k a) := by
  refine Finset.sum_bij (fun a _ ↦ dRefl a)
    (fun a ha ↦ by simp only [Averts, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, by rw [dRefl_isA]; exact ha.2⟩)
    (fun _ _ _ _ h ↦ dRefl_bijective.injective h)
    (fun a ha ↦ ⟨dRefl a, by simp only [Averts, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, by rw [dRefl_isA]; exact ha.2⟩, dRefl_involutive a⟩)
    fun a _ ↦ ?_
  unfold stripProb
  let σΩ : (DVert n m → Bool) → (DVert n m → Bool) := fun ω ↦ ω ∘ dRefl
  have hbijΩ : Function.Bijective σΩ :=
    Function.Involutive.bijective (fun ω ↦ by funext x; simp [σΩ, dRefl_involutive])
  refine (Fintype.sum_bijective σΩ hbijΩ _ _ fun ω ↦ ?_).symm
  have hiff : AAR_t i j k a (ω ∘ dRefl) ↔ AAL_t j i k (dRefl a) ω := by
    have h := @isAAR_comp_dRefl n m ω (dRefl a)
    rw [dRefl_involutive] at h
    have hL := card_Lset_comp_dRefl ω (dRefl a); rw [dRefl_involutive] at hL
    have hR := card_Rset_comp_dRefl ω (dRefl a); rw [dRefl_involutive] at hR
    have hD := card_Dset_comp_dRefl ω (dRefl a); rw [dRefl_involutive] at hD
    simp only [AAR_t, AAL_t, hasType, h, hL, hR, hD]
    tauto
  simp only [σΩ, hiff, stripWeight_comp_dRefl]

private theorem sum_MR_eq_sum_ML (n m r' : ℕ) (pA pB : ℝ) :
    (∑ a ∈ Averts n m, MR_split n m r' pA pB a) =
    ∑ a ∈ Averts n m, ML_split n m r' pA pB a := by
  refine Finset.sum_bij (fun a _ ↦ dRefl a)
    (fun a ha ↦ by simp only [Averts, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, by rw [dRefl_isA]; exact ha.2⟩)
    (fun _ _ _ _ h ↦ dRefl_bijective.injective h)
    (fun a ha ↦ ⟨dRefl a, by simp only [Averts, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, by rw [dRefl_isA]; exact ha.2⟩, dRefl_involutive a⟩)
    fun a _ ↦ ?_
  unfold MR_split ML_split
  let σΩ : (DVert n m → Bool) → (DVert n m → Bool) := fun ω ↦ ω ∘ dRefl
  have hbijΩ : Function.Bijective σΩ :=
    Function.Involutive.bijective (fun ω ↦ by funext x; simp [σΩ, dRefl_involutive])
  refine (Fintype.sum_bijective σΩ hbijΩ _ _ fun ω ↦ ?_).symm
  have hiff : AAR_t 1 3 0 a (ω ∘ dRefl) ↔ AAL_t 3 1 0 (dRefl a) ω := by
    have h := @isAAR_comp_dRefl n m ω (dRefl a); rw [dRefl_involutive] at h
    have hL := card_Lset_comp_dRefl ω (dRefl a); rw [dRefl_involutive] at hL
    have hR := card_Rset_comp_dRefl ω (dRefl a); rw [dRefl_involutive] at hR
    have hD := card_Dset_comp_dRefl ω (dRefl a); rw [dRefl_involutive] at hD
    simp only [AAR_t, AAL_t, hasType, h, hL, hR, hD]
    tauto
  have hcard :
      ((Rset (ω ∘ dRefl) a).filter
        (fun b ↦ (Rset (closeSite (ω ∘ dRefl) b) a).card = r')).card =
      ((Lset ω (dRefl a)).filter (fun b ↦ (Lset (closeSite ω b) (dRefl a)).card = r')).card := by
    have hRa : Rset (ω ∘ dRefl) a = (Lset ω (dRefl a)).image dRefl := by
      simpa [dRefl_involutive] using Rset_comp_dRefl ω (dRefl a)
    rw [hRa]
    refine Finset.card_bij (fun b _ ↦ dRefl b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_image] at hb ⊢
      obtain ⟨⟨b0, hb0, rfl⟩, hc⟩ := hb
      refine ⟨by simpa [dRefl_involutive] using hb0, ?_⟩
      rw [dRefl_involutive]
      have hcc := closeSite_comp_dRefl ω b0
      have hcr := card_Rset_comp_dRefl (closeSite ω b0) (dRefl a)
      rw [dRefl_involutive] at hcr
      rwa [hcc, hcr] at hc
    · intro b₁ _ b₂ _ h; exact dRefl_bijective.injective h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      refine ⟨dRefl b, ?_, dRefl_involutive b⟩
      simp only [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨b, hb.1, rfl⟩, ?_⟩
      have hcc := closeSite_comp_dRefl ω b
      have hcr := card_Rset_comp_dRefl (closeSite ω b) (dRefl a)
      rw [dRefl_involutive] at hcr
      rw [hcc, hcr]; exact hb.2
  simp only [σΩ, hiff, hcard, stripWeight_comp_dRefl]

/-- Identity `3 * P(AAR_t 1 3 0 a) = MR_split 2 a + MR_split 1 a`. -/
private theorem three_mul_AAR_130 {n m : ℕ} (hm : 2 ≤ m) (pA pB : ℝ) (a : DVert n m) :
    3 * stripProb n m pA pB (AAR_t 1 3 0 a) =
      MR_split n m 2 pA pB a + MR_split n m 1 pA pB a := by
  unfold stripProb MR_split
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : AAR_t 1 3 0 a ω
  · simp only [h, ↓reduceIte]
    have hR3 : (Rset ω a).card = 3 := h.2.2.1
    have hpart : (Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = 2) ∪
        (Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = 1) = Rset ω a := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb
        have hspec := close_R_spec hm h.1 hb
        have hne : 1 ≤ (Rset (closeSite ω b) a).card := Finset.one_le_card.mpr hspec.2.2.2.1
        have hle : (Rset (closeSite ω b) a).card ≤ 2 := by
          have := Finset.card_le_card hspec.2.2.1
          rw [Finset.card_erase_of_mem hb, hR3] at this; omega
        by_cases h2 : (Rset (closeSite ω b) a).card = 2
        · exact Or.inl ⟨hb, h2⟩
        · exact Or.inr ⟨hb, by omega⟩
    have hdisj : Disjoint
        ((Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = 2))
        ((Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = 1)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsum : (((Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = 2)).card : ℝ) +
        (((Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = 1)).card : ℝ) = 3 := by
      have hc := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdisj, hR3] at hc
      exact_mod_cast hc
    rw [← hsum, add_mul]
  · simp [h]

/-- Partition of `isAAR ω a` into the 4 disjoint types `(1,2,0), (2,2,0), (1,2,1), (1,3,0)`. -/
private theorem AAR_partition {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (pA pB : ℝ) (a : DVert n m) :
    stripProb n m pA pB (fun ω ↦ isAAR ω a) =
      stripProb n m pA pB (AAR_t 1 2 0 a) +
      stripProb n m pA pB (AAR_t 2 2 0 a) +
      stripProb n m pA pB (AAR_t 1 2 1 a) +
      stripProb n m pA pB (AAR_t 1 3 0 a) := by
  unfold stripProb
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : isAAR ω a
  · have hL : 1 ≤ (Lset ω a).card := Finset.one_le_card.mpr (Lset_nonempty hm h.1 h.2.1)
    have hR : 2 ≤ (Rset ω a).card := card_Rset_ge_two_of_isAAR hm h
    have htot := card_partition hn hm h.1 h.2.1
    -- Only 4 possibilities for `(|L|, |R|, |D|)` with `|L| ≥ 1`, `|R| ≥ 2`, `|L| + |R| + |D| ≤ 4`:
    have hcases : (hasType ω a 1 2 0) ∨ (hasType ω a 2 2 0) ∨ (hasType ω a 1 2 1) ∨ (hasType ω a 1 3 0) := by
      unfold hasType; omega
    rcases hcases with h1 | h2 | h3 | h4
    · have n2 : ¬ hasType ω a 2 2 0 := by unfold hasType at *; omega
      have n3 : ¬ hasType ω a 1 2 1 := by unfold hasType at *; omega
      have n4 : ¬ hasType ω a 1 3 0 := by unfold hasType at *; omega
      simp [AAR_t, h, h1, n2, n3, n4]
    · have n1 : ¬ hasType ω a 1 2 0 := by unfold hasType at *; omega
      have n3 : ¬ hasType ω a 1 2 1 := by unfold hasType at *; omega
      have n4 : ¬ hasType ω a 1 3 0 := by unfold hasType at *; omega
      simp [AAR_t, h, n1, h2, n3, n4]
    · have n1 : ¬ hasType ω a 1 2 0 := by unfold hasType at *; omega
      have n2 : ¬ hasType ω a 2 2 0 := by unfold hasType at *; omega
      have n4 : ¬ hasType ω a 1 3 0 := by unfold hasType at *; omega
      simp [AAR_t, h, n1, n2, h3, n4]
    · have n1 : ¬ hasType ω a 1 2 0 := by unfold hasType at *; omega
      have n2 : ¬ hasType ω a 2 2 0 := by unfold hasType at *; omega
      have n3 : ¬ hasType ω a 1 2 1 := by unfold hasType at *; omega
      simp [AAR_t, h, n1, n2, n3, h4]
  · simp [AAR_t, h]

/-! ### Step 2: The three disjoint target-set double-counting inequalities -/

/-- Generic single-site closing double-counting lemma:
Every arrow `(ω, b)` from a source set with `b ∈ B`, `ω b = true`, landing at `ω' = closeSite ω b`
in target `T`, is uniquely recovered from `(ω', b)` via `ω = openSite ω' b` with `b ∈ Cset ω' a`. -/
private theorem double_count_arrows {n m : ℕ} {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB < 1)
    {a : DVert n m} (ha : isA a = true)
    (S : (DVert n m → Bool) → DVert n m → Prop)
    (T : (DVert n m → Bool) → Prop)
    (hS_sub : ∀ ω b, S ω b → b ∈ dNbrs a ∧ ω b = true ∧ T (closeSite ω b)) :
    (∑ ω : DVert n m → Bool,
      ((Finset.univ.filter (fun b ↦ S ω b)).card : ℝ) * stripWeight pA pB ω) ≤
    (pB / (1 - pB)) *
      (∑ ω' : DVert n m → Bool,
        if T ω' then ((Cset ω' a).card : ℝ) * stripWeight pA pB ω' else 0) := by
  have hqnn : 0 ≤ pB / (1 - pB) := div_nonneg hpB0 (by linarith)
  -- Rewrite LHS as sum over pairs `(ω, b)` with `S ω b`:
  have hLHS :
      (∑ ω : DVert n m → Bool,
        ((Finset.univ.filter (fun b ↦ S ω b)).card : ℝ) * stripWeight pA pB ω) =
      ∑ ω : DVert n m → Bool, ∑ b : DVert n m,
        if S ω b then (pB / (1 - pB)) * stripWeight pA pB (closeSite ω b) else 0 := by
    apply Finset.sum_congr rfl
    intro ω _
    calc ((Finset.univ.filter (fun b ↦ S ω b)).card : ℝ) * stripWeight pA pB ω
        = ∑ b ∈ Finset.univ.filter (fun b ↦ S ω b), stripWeight pA pB ω := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ b : DVert n m, if S ω b then stripWeight pA pB ω else 0 := by
          rw [Finset.sum_filter]
      _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          split_ifs with hS
          · obtain ⟨hbn, hbopen, _⟩ := hS_sub ω b hS
            have hbB : isA b = false := isB_of_adj_isA ha (mem_dNbrs.mp hbn)
            exact stripWeight_close_B (ne_of_lt hpB1) hbB hbopen
          · rfl
  rw [hLHS, Finset.sum_comm]
  -- Rewrite RHS similarly as `∑ b, ∑ ω', if T ω' ∧ b ∈ Cset ω' a then qB * w(ω') else 0`:
  have hRHS :
      (pB / (1 - pB)) *
        (∑ ω' : DVert n m → Bool,
          if T ω' then ((Cset ω' a).card : ℝ) * stripWeight pA pB ω' else 0) =
      ∑ b : DVert n m, ∑ ω' : DVert n m → Bool,
        if T ω' ∧ b ∈ Cset ω' a then (pB / (1 - pB)) * stripWeight pA pB ω' else 0 := by
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω' _
    by_cases hT : T ω'
    · simp only [hT, ↓reduceIte, true_and]
      calc (pB / (1 - pB)) * (((Cset ω' a).card : ℝ) * stripWeight pA pB ω')
          = ((Cset ω' a).card : ℝ) * ((pB / (1 - pB)) * stripWeight pA pB ω') := by ring
        _ = ∑ _b ∈ Cset ω' a, (pB / (1 - pB)) * stripWeight pA pB ω' := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ b : DVert n m, if b ∈ Cset ω' a then (pB / (1 - pB)) * stripWeight pA pB ω' else 0 := by
            rw [← Finset.sum_filter]; congr 1; ext b; simp
    · simp [hT]
  rw [hRHS]
  apply Finset.sum_le_sum
  intro b _
  -- Reindex the `ω'`-sum by the involution `ω ↦ Function.update ω b (!ω b)`:
  let flip (ω : DVert n m → Bool) : DVert n m → Bool := Function.update ω b (!ω b)
  have hflip_inv : Function.Involutive flip := by
    intro ω; funext x
    by_cases h : x = b
    · subst h; simp [flip]
    · simp [flip, h]
  have hflip_sum :
      (∑ ω' : DVert n m → Bool, if T ω' ∧ b ∈ Cset ω' a then (pB / (1 - pB)) * stripWeight pA pB ω' else 0) =
      ∑ ω : DVert n m → Bool, if T (flip ω) ∧ b ∈ Cset (flip ω) a then (pB / (1 - pB)) * stripWeight pA pB (flip ω) else 0 :=
    (Fintype.sum_bijective flip hflip_inv.bijective _ _ (fun _ ↦ rfl)).symm
  rw [hflip_sum]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hS : S ω b
  · obtain ⟨hbn, hbopen, hT⟩ := hS_sub ω b hS
    have hfeq : flip ω = closeSite ω b := by
      funext x; by_cases h : x = b
      · subst h; simp [flip, closeSite, hbopen]
      · simp [flip, closeSite, h]
    have hbC : b ∈ Cset (closeSite ω b) a :=
      mem_Cset.mpr ⟨mem_dNbrs.mp hbn, by simp [closeSite]⟩
    simp [hS, hfeq, hT, hbC]
  · simp only [hS, ↓reduceIte]
    split_ifs
    · exact mul_nonneg hqnn (stripWeight_nonneg hpA0 hpA1 hpB0 hpB1.le _)
    · exact le_rfl

/-- Target 1: `AB_t 1 1 0 a` (`|C| = 2`). -/
private theorem target1_ineq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB < 1)
    {a : DVert n m} (ha : isA a = true) :
    2 * stripProb n m pA pB (AAR_t 1 2 0 a) + 2 * stripProb n m pA pB (AAL_t 2 1 0 a) ≤
      2 * (pB / (1 - pB)) * stripProb n m pA pB (AB_t 1 1 0 a) := by
  let S (ω : DVert n m → Bool) (b : DVert n m) : Prop :=
    (AAR_t 1 2 0 a ω ∧ b ∈ Rset ω a) ∨ (AAL_t 2 1 0 a ω ∧ b ∈ Lset ω a)
  have hsub : ∀ ω b, S ω b → b ∈ dNbrs a ∧ ω b = true ∧ AB_t 1 1 0 a (closeSite ω b) := by
    intro ω b hS
    rcases hS with ⟨hAAR, hbR⟩ | ⟨hAAL, hbL⟩
    · have hspec := close_R_spec hm hAAR.1 hbR
      have hL1 : (Lset (closeSite ω b) a).card = 1 := by rw [hspec.2.1]; exact hAAR.2.1
      have hR1 : (Rset (closeSite ω b) a).card = 1 := by
        have hpos : 1 ≤ (Rset (closeSite ω b) a).card := Finset.one_le_card.mpr hspec.2.2.2.1
        have hle := Finset.card_le_card hspec.2.2.1
        rw [Finset.card_erase_of_mem hbR, hAAR.2.2.1] at hle; omega
      have hD0 : (Dset (closeSite ω b) a).card = 0 := by
        have := hspec.2.2.2.2; rw [hAAR.2.2.2, hAAR.2.2.1, hR1] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Rset.mp hbR).1, Rset_open hbR,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL1, hR1, hD0⟩
    · have hspec := close_L_spec hm hAAL.1 hbL
      have hR1 : (Rset (closeSite ω b) a).card = 1 := by rw [hspec.2.1]; exact hAAL.2.2.1
      have hL1 : (Lset (closeSite ω b) a).card = 1 := by
        have hpos : 1 ≤ (Lset (closeSite ω b) a).card := Finset.one_le_card.mpr hspec.2.2.2.1
        have hle := Finset.card_le_card hspec.2.2.1
        rw [Finset.card_erase_of_mem hbL, hAAL.2.1] at hle; omega
      have hD0 : (Dset (closeSite ω b) a).card = 0 := by
        have := hspec.2.2.2.2; rw [hAAL.2.2.2, hAAL.2.1, hL1] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Lset.mp hbL).1, Lset_open hbL,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL1, hR1, hD0⟩
  have hdc := double_count_arrows hpA0 hpA1 hpB0 hpB1 ha S (AB_t 1 1 0 a) hsub
  have hLHS :
      2 * stripProb n m pA pB (AAR_t 1 2 0 a) + 2 * stripProb n m pA pB (AAL_t 2 1 0 a) =
      ∑ ω : DVert n m → Bool, ((Finset.univ.filter (fun b ↦ S ω b)).card : ℝ) * stripWeight pA pB ω := by
    unfold stripProb
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h1 : AAR_t 1 2 0 a ω
    · have h2 : ¬ AAL_t 2 1 0 a ω := fun h ↦ by have := h1.2.1; have := h.2.1; omega
      have hf : Finset.univ.filter (fun b ↦ S ω b) = Rset ω a := by
        ext b; simp [S, h1, h2]
      rw [hf, h1.2.2.1]; simp [h1, h2]
    · by_cases h2 : AAL_t 2 1 0 a ω
      · have hf : Finset.univ.filter (fun b ↦ S ω b) = Lset ω a := by
          ext b; simp [S, h1, h2]
        rw [hf, h2.2.1]; simp [h1, h2]
      · have hf : Finset.univ.filter (fun b ↦ S ω b) = ∅ := by
          ext b; simp [S, h1, h2]
        rw [hf]; simp [h1, h2]
  have hRHS :
      (pB / (1 - pB)) *
        (∑ ω' : DVert n m → Bool,
          if AB_t 1 1 0 a ω' then ((Cset ω' a).card : ℝ) * stripWeight pA pB ω' else 0) =
      2 * (pB / (1 - pB)) * stripProb n m pA pB (AB_t 1 1 0 a) := by
    unfold stripProb
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω' _
    by_cases hT : AB_t 1 1 0 a ω'
    · have hC : (Cset ω' a).card = 2 := by
        have htot := card_partition hn hm ha hT.1.2.1
        have := hT.2.1; have := hT.2.2.1; have := hT.2.2.2; omega
      simp [hT, hC]; ring
    · simp [hT]
  rw [hLHS, ← hRHS]
  convert hdc using 2
  congr 3
  ext b; simp

/-- Target 2: `AB_t 2 1 0 a` (`|C| = 1`). -/
private theorem target2_ineq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB < 1)
    {a : DVert n m} (ha : isA a = true) :
    2 * stripProb n m pA pB (AAR_t 2 2 0 a) + ML_split n m 2 pA pB a ≤
      (pB / (1 - pB)) * stripProb n m pA pB (AB_t 2 1 0 a) := by
  let S (ω : DVert n m → Bool) (b : DVert n m) : Prop :=
    (AAR_t 2 2 0 a ω ∧ b ∈ Rset ω a) ∨
    (AAL_t 3 1 0 a ω ∧ b ∈ Lset ω a ∧ (Lset (closeSite ω b) a).card = 2)
  have hsub : ∀ ω b, S ω b → b ∈ dNbrs a ∧ ω b = true ∧ AB_t 2 1 0 a (closeSite ω b) := by
    intro ω b hS
    rcases hS with ⟨hAAR, hbR⟩ | ⟨hAAL, hbL, hL2⟩
    · have hspec := close_R_spec hm hAAR.1 hbR
      have hL2 : (Lset (closeSite ω b) a).card = 2 := by rw [hspec.2.1]; exact hAAR.2.1
      have hR1 : (Rset (closeSite ω b) a).card = 1 := by
        have hpos : 1 ≤ (Rset (closeSite ω b) a).card := Finset.one_le_card.mpr hspec.2.2.2.1
        have hle := Finset.card_le_card hspec.2.2.1
        rw [Finset.card_erase_of_mem hbR, hAAR.2.2.1] at hle; omega
      have hD0 : (Dset (closeSite ω b) a).card = 0 := by
        have := hspec.2.2.2.2; rw [hAAR.2.2.2, hAAR.2.2.1, hR1] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Rset.mp hbR).1, Rset_open hbR,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL2, hR1, hD0⟩
    · have hspec := close_L_spec hm hAAL.1 hbL
      have hR1 : (Rset (closeSite ω b) a).card = 1 := by rw [hspec.2.1]; exact hAAL.2.2.1
      have hD0 : (Dset (closeSite ω b) a).card = 0 := by
        have := hspec.2.2.2.2; rw [hAAL.2.2.2, hAAL.2.1, hL2] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Lset.mp hbL).1, Lset_open hbL,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL2, hR1, hD0⟩
  have hdc := double_count_arrows hpA0 hpA1 hpB0 hpB1 ha S (AB_t 2 1 0 a) hsub
  have hLHS :
      2 * stripProb n m pA pB (AAR_t 2 2 0 a) + ML_split n m 2 pA pB a =
      ∑ ω : DVert n m → Bool, ((Finset.univ.filter (fun b ↦ S ω b)).card : ℝ) * stripWeight pA pB ω := by
    unfold stripProb ML_split
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h1 : AAR_t 2 2 0 a ω
    · have h2 : ¬ AAL_t 3 1 0 a ω := fun h ↦ by have := h1.2.1; have := h.2.1; omega
      have hf : Finset.univ.filter (fun b ↦ S ω b) = Rset ω a := by
        ext b; simp [S, h1, h2]
      rw [hf, h1.2.2.1]; simp [h1, h2]
    · by_cases h2 : AAL_t 3 1 0 a ω
      · have hf : Finset.univ.filter (fun b ↦ S ω b) =
            (Lset ω a).filter (fun b ↦ (Lset (closeSite ω b) a).card = 2) := by
          ext b; simp [S, h1, h2]
        rw [hf]; simp [h1, h2]
      · have hf : Finset.univ.filter (fun b ↦ S ω b) = ∅ := by
          ext b; simp [S, h1, h2]
        rw [hf]; simp [h1, h2]
  have hRHS :
      (pB / (1 - pB)) *
        (∑ ω' : DVert n m → Bool,
          if AB_t 2 1 0 a ω' then ((Cset ω' a).card : ℝ) * stripWeight pA pB ω' else 0) =
      (pB / (1 - pB)) * stripProb n m pA pB (AB_t 2 1 0 a) := by
    unfold stripProb
    congr 1
    apply Finset.sum_congr rfl
    intro ω' _
    by_cases hT : AB_t 2 1 0 a ω'
    · have hC : (Cset ω' a).card = 1 := by
        have htot := card_partition hn hm ha hT.1.2.1
        have := hT.2.1; have := hT.2.2.1; have := hT.2.2.2; omega
      simp [hT, hC]
    · simp [hT]
  rw [hLHS, ← hRHS]
  convert hdc using 2
  congr 3
  ext b; simp

/-- Target 3: `AB_t 1 1 1 a` (`|C| = 1`). -/
private theorem target3_ineq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB < 1)
    {a : DVert n m} (ha : isA a = true) :
    2 * stripProb n m pA pB (AAR_t 1 2 1 a) + 2 * stripProb n m pA pB (AAL_t 2 1 1 a) +
      MR_split n m 1 pA pB a + ML_split n m 1 pA pB a ≤
      (pB / (1 - pB)) * stripProb n m pA pB (AB_t 1 1 1 a) := by
  let S (ω : DVert n m → Bool) (b : DVert n m) : Prop :=
    (AAR_t 1 2 1 a ω ∧ b ∈ Rset ω a) ∨
    (AAL_t 2 1 1 a ω ∧ b ∈ Lset ω a) ∨
    (AAR_t 1 3 0 a ω ∧ b ∈ Rset ω a ∧ (Rset (closeSite ω b) a).card = 1) ∨
    (AAL_t 3 1 0 a ω ∧ b ∈ Lset ω a ∧ (Lset (closeSite ω b) a).card = 1)
  have hsub : ∀ ω b, S ω b → b ∈ dNbrs a ∧ ω b = true ∧ AB_t 1 1 1 a (closeSite ω b) := by
    intro ω b hS
    rcases hS with ⟨hAAR, hbR⟩ | ⟨hAAL, hbL⟩ | ⟨hAAR, hbR, hR1⟩ | ⟨hAAL, hbL, hL1⟩
    · have hspec := close_R_spec hm hAAR.1 hbR
      have hL1 : (Lset (closeSite ω b) a).card = 1 := by rw [hspec.2.1]; exact hAAR.2.1
      have hR1 : (Rset (closeSite ω b) a).card = 1 := by
        have hpos : 1 ≤ (Rset (closeSite ω b) a).card := Finset.one_le_card.mpr hspec.2.2.2.1
        have hle := Finset.card_le_card hspec.2.2.1
        rw [Finset.card_erase_of_mem hbR, hAAR.2.2.1] at hle; omega
      have hD1 : (Dset (closeSite ω b) a).card = 1 := by
        have := hspec.2.2.2.2; rw [hAAR.2.2.2, hAAR.2.2.1, hR1] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Rset.mp hbR).1, Rset_open hbR,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL1, hR1, hD1⟩
    · have hspec := close_L_spec hm hAAL.1 hbL
      have hR1 : (Rset (closeSite ω b) a).card = 1 := by rw [hspec.2.1]; exact hAAL.2.2.1
      have hL1 : (Lset (closeSite ω b) a).card = 1 := by
        have hpos : 1 ≤ (Lset (closeSite ω b) a).card := Finset.one_le_card.mpr hspec.2.2.2.1
        have hle := Finset.card_le_card hspec.2.2.1
        rw [Finset.card_erase_of_mem hbL, hAAL.2.1] at hle; omega
      have hD1 : (Dset (closeSite ω b) a).card = 1 := by
        have := hspec.2.2.2.2; rw [hAAL.2.2.2, hAAL.2.1, hL1] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Lset.mp hbL).1, Lset_open hbL,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL1, hR1, hD1⟩
    · have hspec := close_R_spec hm hAAR.1 hbR
      have hL1 : (Lset (closeSite ω b) a).card = 1 := by rw [hspec.2.1]; exact hAAR.2.1
      have hD1 : (Dset (closeSite ω b) a).card = 1 := by
        have := hspec.2.2.2.2; rw [hAAR.2.2.2, hAAR.2.2.1, hR1] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Rset.mp hbR).1, Rset_open hbR,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL1, hR1, hD1⟩
    · have hspec := close_L_spec hm hAAL.1 hbL
      have hR1 : (Rset (closeSite ω b) a).card = 1 := by rw [hspec.2.1]; exact hAAL.2.2.1
      have hD1 : (Dset (closeSite ω b) a).card = 1 := by
        have := hspec.2.2.2.2; rw [hAAL.2.2.2, hAAL.2.1, hL1] at this; omega
      exact ⟨mem_dNbrs.mpr (mem_Lset.mp hbL).1, Lset_open hbL,
        isAB_of_Rset_card_one hm ha hspec.1 hR1, hL1, hR1, hD1⟩
  have hdc := double_count_arrows hpA0 hpA1 hpB0 hpB1 ha S (AB_t 1 1 1 a) hsub
  have hLHS :
      2 * stripProb n m pA pB (AAR_t 1 2 1 a) + 2 * stripProb n m pA pB (AAL_t 2 1 1 a) +
        MR_split n m 1 pA pB a + ML_split n m 1 pA pB a =
      ∑ ω : DVert n m → Bool, ((Finset.univ.filter (fun b ↦ S ω b)).card : ℝ) * stripWeight pA pB ω := by
    unfold stripProb MR_split ML_split
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h1 : AAR_t 1 2 1 a ω
    · have h2 : ¬ AAL_t 2 1 1 a ω := fun h ↦ by have := h1.2.1; have := h.2.1; omega
      have h3 : ¬ AAR_t 1 3 0 a ω := fun h ↦ by have := h1.2.2.1; have := h.2.2.1; omega
      have h4 : ¬ AAL_t 3 1 0 a ω := fun h ↦ by have := h1.2.1; have := h.2.1; omega
      have hf : Finset.univ.filter (fun b ↦ S ω b) = Rset ω a := by ext b; simp [S, h1, h2, h3, h4]
      rw [hf, h1.2.2.1]; simp [h1, h2, h3, h4]
    · by_cases h2 : AAL_t 2 1 1 a ω
      · have h3 : ¬ AAR_t 1 3 0 a ω := fun h ↦ by have := h2.2.1; have := h.2.1; omega
        have h4 : ¬ AAL_t 3 1 0 a ω := fun h ↦ by have := h2.2.1; have := h.2.1; omega
        have hf : Finset.univ.filter (fun b ↦ S ω b) = Lset ω a := by ext b; simp [S, h1, h2, h3, h4]
        rw [hf, h2.2.1]; simp [h1, h2, h3, h4]
      · by_cases h3 : AAR_t 1 3 0 a ω
        · have h4 : ¬ AAL_t 3 1 0 a ω := fun h ↦ by have := h3.2.1; have := h.2.1; omega
          have hf : Finset.univ.filter (fun b ↦ S ω b) =
              (Rset ω a).filter (fun b ↦ (Rset (closeSite ω b) a).card = 1) := by
            ext b; simp [S, h1, h2, h3, h4]
          rw [hf]; simp [h1, h2, h3, h4]
        · by_cases h4 : AAL_t 3 1 0 a ω
          · have hf : Finset.univ.filter (fun b ↦ S ω b) =
                (Lset ω a).filter (fun b ↦ (Lset (closeSite ω b) a).card = 1) := by
              ext b; simp [S, h1, h2, h3, h4]
            rw [hf]; simp [h1, h2, h3, h4]
          · have hf : Finset.univ.filter (fun b ↦ S ω b) = ∅ := by ext b; simp [S, h1, h2, h3, h4]
            rw [hf]; simp [h1, h2, h3, h4]
  have hRHS :
      (pB / (1 - pB)) *
        (∑ ω' : DVert n m → Bool,
          if AB_t 1 1 1 a ω' then ((Cset ω' a).card : ℝ) * stripWeight pA pB ω' else 0) =
      (pB / (1 - pB)) * stripProb n m pA pB (AB_t 1 1 1 a) := by
    unfold stripProb
    congr 1
    apply Finset.sum_congr rfl
    intro ω' _
    by_cases hT : AB_t 1 1 1 a ω'
    · have hC : (Cset ω' a).card = 1 := by
        have htot := card_partition hn hm ha hT.1.2.1
        have := hT.2.1; have := hT.2.2.1; have := hT.2.2.2; omega
      simp [hT, hC]
    · simp [hT]
  rw [hLHS, ← hRHS]
  convert hdc using 2
  congr 3
  ext b; simp

/-- Disjoint sum of `AB_t 1 1 0`, `AB_t 2 1 0`, `AB_t 1 1 1` is at most `isAB`. -/
private theorem AB_types_le_AB {n m : ℕ} {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) (a : DVert n m) :
    stripProb n m pA pB (AB_t 1 1 0 a) +
      stripProb n m pA pB (AB_t 2 1 0 a) +
      stripProb n m pA pB (AB_t 1 1 1 a) ≤
    stripProb n m pA pB (fun ω ↦ isAB ω a) := by
  unfold stripProb
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have hw := stripWeight_nonneg hpA0 hpA1 hpB0 hpB1 ω
  by_cases hAB : isAB ω a
  · by_cases h1 : hasType ω a 1 1 0
    · have n2 : ¬ hasType ω a 2 1 0 := by unfold hasType at *; omega
      have n3 : ¬ hasType ω a 1 1 1 := by unfold hasType at *; omega
      simp [AB_t, hAB, h1, n2, n3]
    · by_cases h2 : hasType ω a 2 1 0
      · have n3 : ¬ hasType ω a 1 1 1 := by unfold hasType at *; omega
        simp [AB_t, hAB, h1, h2, n3]
      · by_cases h3 : hasType ω a 1 1 1
        · simp [AB_t, hAB, h1, h2, h3]
        · simp [AB_t, hAB, h1, h2, h3, hw]
  · simp [AB_t, hAB]

/-- Pointwise injection: `#{a ∈ A : isAB ω a} ≤ #{b ∈ B : isPiv ω b}`. -/
private theorem sum_AB_le_sum_B {n m : ℕ} (hm : 2 ≤ m) {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    (∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isAB ω a)) ≤
    ∑ b ∈ Bverts n m, stripProb n m pA pB (fun ω ↦ isPiv ω b) := by
  unfold stripProb
  rw [Finset.sum_comm, Finset.sum_comm (s := Bverts n m)]
  apply Finset.sum_le_sum
  intro ω _
  have hw := stripWeight_nonneg hpA0 hpA1 hpB0 hpB1 ω
  have h1 : (∑ a ∈ Averts n m, if isAB ω a then stripWeight pA pB ω else 0) =
      (((Averts n m).filter (fun a ↦ isAB ω a)).card : ℝ) * stripWeight pA pB ω := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ b ∈ Bverts n m, if isPiv ω b then stripWeight pA pB ω else 0) =
      (((Bverts n m).filter (fun b ↦ isPiv ω b)).card : ℝ) * stripWeight pA pB ω := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  apply mul_le_mul_of_nonneg_right _ hw
  norm_cast
  -- Map each `a` with `isAB ω a` to its chosen pivotal neighbor `b ∈ Rset ω a`:
  let f : DVert n m → DVert n m := fun a ↦
    if h : isAB ω a then Classical.choose h.2.2 else a
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    have hAB : isAB ω a := (Finset.mem_filter.mp ha).2
    have hspec := Classical.choose_spec hAB.2.2
    have hbR : f a ∈ Rset ω a := by simp only [f, dite_eq_left hAB]; exact hspec.1
    have hbpiv : isPiv ω (f a) := by simp only [f, dite_eq_left hAB]; exact hspec.2
    have hbB : isA (f a) = false := isB_of_adj_isA hAB.1 (mem_Rset.mp hbR).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩, hbpiv⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hAB₁ : isAB ω a₁ := (Finset.mem_filter.mp ha₁).2
    have hAB₂ : isAB ω a₂ := (Finset.mem_filter.mp ha₂).2
    have hb₁ : f a₁ ∈ Rset ω a₁ := by simp only [f, dite_eq_left hAB₁]; exact (Classical.choose_spec hAB₁.2.2).1
    have hb₂ : f a₂ ∈ Rset ω a₂ := by simp only [f, dite_eq_left hAB₂]; exact (Classical.choose_spec hAB₂.2.2).1
    rw [← heq] at hb₂
    exact AB_unique_parent hm hAB₁.1 hAB₁.2.1 hb₁ hAB₂.2.1 hb₂

/-- **Sharp discharging differential inequality on `D_{n,m}`**:
`pA * ∂_{pA} R ≤ ((2 - pB) / (2 * (1 - pB))) * (pB * ∂_{pB} R)` for all `pA, pB ∈ (0, 1)`. -/
theorem discharging_ineq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB < 1) :
    pA * dStrip_dpA n m pA pB ≤
      ((2 - pB) / (2 * (1 - pB))) * (pB * dStrip_dpB n m pA pB) := by
  rw [pA_mul_dStrip_dpA, pB_mul_dStrip_dpB]
  set qB : ℝ := pB / (1 - pB)
  have hqnn : 0 ≤ qB := div_nonneg hpB0 (by linarith)
  have h1q : (2 - pB) / (2 * (1 - pB)) = 1 + qB / 2 := by
    have hne : 1 - pB ≠ 0 := by linarith
    dsimp [qB]; field_simp; ring
  rw [h1q]
  -- Step A: `E[N_A] = E[N_AAR] + E[N_AB]`
  have hNA_split :
      (∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isPiv ω a)) =
      (∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isAAR ω a)) +
      (∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isAB ω a)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have haA : isA a = true := (Finset.mem_filter.mp ha).2
    unfold stripProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hp : isPiv ω a
    · by_cases hex : ∃ b ∈ Rset ω a, isPiv ω b
      · have hAB : isAB ω a := ⟨haA, hp, hex⟩
        have hnot : ¬ isAAR ω a := fun h ↦ by obtain ⟨b, hbR, hbp⟩ := hex; exact h.2.2 b hbR hbp
        simp [hp, hAB, hnot]
      · push Not at hex
        have hAAR : isAAR ω a := ⟨haA, hp, hex⟩
        have hnot : ¬ isAB ω a := fun ⟨_, _, b, hbR, hbp⟩ ↦ hex b hbR hbp
        simp [hp, hAAR, hnot]
    · have n1 : ¬ isAAR ω a := fun h ↦ hp h.2.1
      have n2 : ¬ isAB ω a := fun h ↦ hp h.2.1
      simp [hp, n1, n2]
  -- Step B: Sum the 3 target inequalities over `a ∈ Averts n m`
  have hT1 :
      2 * (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 1 2 0 a)) +
      2 * (∑ a ∈ Averts n m, stripProb n m pA pB (AAL_t 2 1 0 a)) ≤
      2 * qB * (∑ a ∈ Averts n m, stripProb n m pA pB (AB_t 1 1 0 a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a ha ↦ target1_ineq hn hm hpA0 hpA1 hpB0 hpB1 (Finset.mem_filter.mp ha).2
  have hT2 :
      2 * (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 2 2 0 a)) +
      (∑ a ∈ Averts n m, ML_split n m 2 pA pB a) ≤
      qB * (∑ a ∈ Averts n m, stripProb n m pA pB (AB_t 2 1 0 a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a ha ↦ target2_ineq hn hm hpA0 hpA1 hpB0 hpB1 (Finset.mem_filter.mp ha).2
  have hT3 :
      2 * (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 1 2 1 a)) +
      2 * (∑ a ∈ Averts n m, stripProb n m pA pB (AAL_t 2 1 1 a)) +
      (∑ a ∈ Averts n m, MR_split n m 1 pA pB a) +
      (∑ a ∈ Averts n m, ML_split n m 1 pA pB a) ≤
      qB * (∑ a ∈ Averts n m, stripProb n m pA pB (AB_t 1 1 1 a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a ha ↦ target3_ineq hn hm hpA0 hpA1 hpB0 hpB1 (Finset.mem_filter.mp ha).2
  -- Apply reflection symmetries:
  rw [← sum_AAR_eq_sum_AAL n m 1 2 0 pA pB] at hT1
  rw [← sum_MR_eq_sum_ML n m 2 pA pB] at hT2
  rw [← sum_AAR_eq_sum_AAL n m 1 2 1 pA pB, ← sum_MR_eq_sum_ML n m 1 pA pB] at hT3
  -- Nonnegativity of `MR_split`:
  have hMR12_nn : 0 ≤ ∑ a ∈ Averts n m, MR_split n m 2 pA pB a :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun ω _ ↦ by
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (stripWeight_nonneg hpA0 hpA1 hpB0 hpB1.le ω)
      · exact le_rfl
  have hMR3_nn : 0 ≤ ∑ a ∈ Averts n m, MR_split n m 1 pA pB a :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun ω _ ↦ by
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (stripWeight_nonneg hpA0 hpA1 hpB0 hpB1.le ω)
      · exact le_rfl
  have h130 :
      3 * (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 1 3 0 a)) =
      (∑ a ∈ Averts n m, MR_split n m 2 pA pB a) +
      (∑ a ∈ Averts n m, MR_split n m 1 pA pB a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ three_mul_AAR_130 hm pA pB a
  have hAAR_tot :
      (∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isAAR ω a)) =
      (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 1 2 0 a)) +
      (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 2 2 0 a)) +
      (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 1 2 1 a)) +
      (∑ a ∈ Averts n m, stripProb n m pA pB (AAR_t 1 3 0 a)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ AAR_partition hn hm pA pB a
  have hAB_sub :
      (∑ a ∈ Averts n m, stripProb n m pA pB (AB_t 1 1 0 a)) +
      (∑ a ∈ Averts n m, stripProb n m pA pB (AB_t 2 1 0 a)) +
      (∑ a ∈ Averts n m, stripProb n m pA pB (AB_t 1 1 1 a)) ≤
      ∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isAB ω a) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ AB_types_le_AB hpA0 hpA1 hpB0 hpB1.le a
  have hAB_111_nn : 0 ≤ ∑ a ∈ Averts n m, stripProb n m pA pB (AB_t 1 1 1 a) :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun ω _ ↦ by
      split_ifs
      · exact stripWeight_nonneg hpA0 hpA1 hpB0 hpB1.le ω
      · exact le_rfl
  have hAAR_le :
      (∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isAAR ω a)) ≤
      (qB / 2) * (∑ a ∈ Averts n m, stripProb n m pA pB (fun ω ↦ isAB ω a)) := by
    have hqAB := mul_le_mul_of_nonneg_left hAB_sub (show 0 ≤ qB / 2 by linarith)
    have hq111 := mul_nonneg (show 0 ≤ qB / 4 by linarith) hAB_111_nn
    linarith
  have hAB_le_B := sum_AB_le_sum_B (n := n) hm hpA0 hpA1 hpB0 hpB1.le
  have hmul := mul_le_mul_of_nonneg_left hAB_le_B (show 0 ≤ 1 + qB / 2 by linarith)
  linarith

/-! ### Parabolic characteristic integration (Theorem 3.2(1)) -/

/-- **Exact finite-strip parabolic monotonicity**: for all `n, m ≥ 2` and `u ∈ (0, 1)`,
`stripCrossProb n m 1 (1 - √(1 - u²(2 - u))) ≤ stripCrossProb n m u u`. -/
theorem stripCrossProb_parabolic_le {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    stripCrossProb n m 1 (1 - Real.sqrt (1 - u ^ 2 * (2 - u))) ≤ stripCrossProb n m u u := by
  set K : ℝ := u ^ 2 * (2 - u)
  have hK0 : 0 < K := mul_pos (sq_pos_of_pos hu0) (by linarith)
  have hKu : K < u := by
    have : u - K = u * (1 - u) ^ 2 := by dsimp [K]; ring
    have : 0 < u * (1 - u) ^ 2 := mul_pos hu0 (sq_pos_of_pos (by linarith))
    linarith
  let pB (t : ℝ) : ℝ := 1 - Real.sqrt (1 - K / t)
  let g (t : ℝ) : ℝ := stripCrossProb n m t (pB t)
  -- For `t ∈ [u, 1]`, `1 - K / t > 0` and `pB t ∈ (0, 1)`:
  have hrad_pos : ∀ t ∈ Icc u 1, 0 < 1 - K / t := by
    intro t ⟨htu, _⟩
    have ht0 : 0 < t := lt_of_lt_of_le hu0 htu
    have hKt : K / t ≤ K / u := div_le_div_of_nonneg_left hK0.le hu0 htu
    have hKu1 : K / u < 1 := (div_lt_one hu0).mpr hKu
    linarith
  have hpB_bounds : ∀ t ∈ Icc u 1, 0 < pB t ∧ pB t < 1 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu0 ht.1
    have hKt_pos : 0 < K / t := div_pos hK0 ht0
    have hrad : 0 < 1 - K / t := hrad_pos t ht
    have hsq_pos : 0 < Real.sqrt (1 - K / t) := Real.sqrt_pos.mpr hrad
    have hsq_lt : Real.sqrt (1 - K / t) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    exact ⟨by dsimp [pB]; linarith, by dsimp [pB]; linarith⟩
  -- Derivative of `pB` on `Icc u 1`:
  have hpB_deriv : ∀ t ∈ Icc u 1,
      HasDerivAt pB (-(K / t ^ 2) / (2 * Real.sqrt (1 - K / t))) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hu0 ht.1)
    have hrad_ne : 1 - K / t ≠ 0 := ne_of_gt (hrad_pos t ht)
    have hdiv : HasDerivAt (fun x ↦ K / x) (-(K / t ^ 2)) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul K
    have hsub : HasDerivAt (fun x ↦ 1 - K / x) (0 - -(K / t ^ 2)) t :=
      (hasDerivAt_const t (1 : ℝ)).fun_sub hdiv
    have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (1 - K / x))
        ((0 - -(K / t ^ 2)) / (2 * Real.sqrt (1 - K / t))) t := by
      have h1 := (hasDerivAt_sqrt_pos (hrad_pos t ht)).comp t hsub
      exact h1.congr_deriv (by ring)
    have hfin := (hasDerivAt_const t (1 : ℝ)).fun_sub hsqrt
    convert hfin using 1; ring
  -- Derivative of `g(t) = stripCrossProb n m t (pB t)` on `Icc u 1`:
  -- Use `HasDerivAt` of finite sum of products directly via `HasDerivAt.finset_prod`!
  have hg_deriv : ∀ t ∈ Icc u 1,
      HasDerivAt g
        (dStrip_dpA n m t (pB t) +
          (-(K / t ^ 2) / (2 * Real.sqrt (1 - K / t))) * dStrip_dpB n m t (pB t)) t := by
    intro t ht
    set dpB : ℝ := -(K / t ^ 2) / (2 * Real.sqrt (1 - K / t))
    have hdpB : HasDerivAt pB dpB t := hpB_deriv t ht
    have hsite (ω : DVert n m → Bool) (v : DVert n m) :
        HasDerivAt (fun x ↦ siteWeight x (pB x) ω v)
          ((if isA v then (if ω v then (1 : ℝ) else -1) else 0) +
           dpB * (if isA v = false then (if ω v then (1 : ℝ) else -1) else 0)) t := by
      unfold siteWeight
      by_cases hA : isA v = true
      · simp only [hA, ↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
        cases hω : ω v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        · simp only [↓reduceIte]; exact hasDerivAt_id t
      · have hB : isA v = false := Bool.eq_false_iff.mpr hA
        simp only [hB, Bool.false_eq_true, ↓reduceIte, zero_add]
        cases hω : ω v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hdpB
        · simp only [↓reduceIte]; simpa using hdpB
    have hsum : HasDerivAt g
        (∑ ω : DVert n m → Bool, if hasLR ω then
          ∑ v : DVert n m,
            ((if isA v then (if ω v then (1 : ℝ) else -1) else 0) +
             dpB * (if isA v = false then (if ω v then (1 : ℝ) else -1) else 0)) *
              stripWeightWithout v t (pB t) ω
        else 0) t := by
      unfold g stripCrossProb stripProb
      refine HasDerivAt.fun_sum fun ω _ ↦ ?_
      by_cases hLR : hasLR ω
      · simp only [hLR, ↓reduceIte]
        simp only [stripWeight, stripWeightWithout]
        exact hasDerivAt_finset_prod Finset.univ
          (fun v x ↦ siteWeight x (pB x) ω v) _ t (fun v _ ↦ hsite ω v)
      · simp only [hLR, ↓reduceIte]; exact hasDerivAt_const t 0
    convert hsum using 1
    -- Split the sum into the `A` part (`dStrip_dpA`) and `dpB * B` part (`dpB * dStrip_dpB`):
    have hA_eq : dStrip_dpA n m t (pB t) =
        ∑ ω : DVert n m → Bool, if hasLR ω then
          ∑ v : DVert n m, (if isA v then (if ω v then (1 : ℝ) else -1) else 0) *
            stripWeightWithout v t (pB t) ω else 0 := by
      have h1 := (hasDerivAt_stripCrossProb_pA n m t (pB t)).deriv
      -- Or directly reuse the algebra from `hasDerivAt_stripCrossProb_pA`:
      unfold dStrip_dpA
      calc ∑ a ∈ Averts n m, ∑ ω : DVert n m → Bool,
            (if isPiv ω a then stripWeightWithout a t (pB t) ω else 0)
          = ∑ a ∈ Averts n m, ∑ ω : DVert n m → Bool,
              (if hasLR ω then (if ω a then (1 : ℝ) else -1) * stripWeightWithout a t (pB t) ω else 0) :=
            Finset.sum_congr rfl fun a _ ↦ (signed_sum_eq_piv t (pB t) a).symm
        _ = ∑ ω : DVert n m → Bool, ∑ a ∈ Averts n m,
              (if hasLR ω then (if ω a then (1 : ℝ) else -1) * stripWeightWithout a t (pB t) ω else 0) :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro ω _
            by_cases hLR : hasLR ω
            · simp only [hLR, ↓reduceIte, Averts, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro v _; by_cases hA : isA v = true <;> simp [hA]
            · simp [hLR]
    have hB_eq : dStrip_dpB n m t (pB t) =
        ∑ ω : DVert n m → Bool, if hasLR ω then
          ∑ v : DVert n m, (if isA v = false then (if ω v then (1 : ℝ) else -1) else 0) *
            stripWeightWithout v t (pB t) ω else 0 := by
      unfold dStrip_dpB
      calc ∑ b ∈ Bverts n m, ∑ ω : DVert n m → Bool,
            (if isPiv ω b then stripWeightWithout b t (pB t) ω else 0)
          = ∑ b ∈ Bverts n m, ∑ ω : DVert n m → Bool,
              (if hasLR ω then (if ω b then (1 : ℝ) else -1) * stripWeightWithout b t (pB t) ω else 0) :=
            Finset.sum_congr rfl fun b _ ↦ (signed_sum_eq_piv t (pB t) b).symm
        _ = ∑ ω : DVert n m → Bool, ∑ b ∈ Bverts n m,
              (if hasLR ω then (if ω b then (1 : ℝ) else -1) * stripWeightWithout b t (pB t) ω else 0) :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro ω _
            by_cases hLR : hasLR ω
            · simp only [hLR, ↓reduceIte, Bverts, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro v _; by_cases hB : isA v = false <;> simp [hB]
            · simp [hLR]
    rw [hA_eq, hB_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hLR : hasLR ω
    · simp only [hLR, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _; ring
    · simp [hLR]
  -- Now show `g` is antitone on `Icc u 1`:
  have hanti : AntitoneOn g (Icc u 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc u 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht_icc : t ∈ Icc u 1 := interior_subset ht
    rw [(hg_deriv t ht_icc).deriv]
    have ht0 : 0 < t := lt_of_lt_of_le hu0 ht_icc.1
    have ht1 : t ≤ 1 := ht_icc.2
    have ⟨hpB0, hpB1⟩ := hpB_bounds t ht_icc
    have hrad : 0 < 1 - K / t := hrad_pos t ht_icc
    have hsq : Real.sqrt (1 - K / t) = 1 - pB t := by dsimp [pB]; ring
    have hK_eq : K / t = pB t * (2 - pB t) := by
      have hsq2 : (1 - pB t) ^ 2 = 1 - K / t := by rw [← hsq, Real.sq_sqrt hrad.le]
      nlinarith
    have hcoeff : -(K / t ^ 2) / (2 * Real.sqrt (1 - K / t)) =
        -(1 / t) * ((2 - pB t) / (2 * (1 - pB t))) * pB t := by
      rw [hsq]
      have hne_t : t ≠ 0 := ne_of_gt ht0
      have hne_pB : 1 - pB t ≠ 0 := by linarith
      have hKt2 : K / t ^ 2 = (K / t) / t := by ring
      rw [hKt2, hK_eq]
      field_simp
    rw [hcoeff]
    have hdis := discharging_ineq hn hm ht0.le ht1 hpB0.le hpB1
    have h1 : t * (dStrip_dpA n m t (pB t) +
        (-(1 / t) * ((2 - pB t) / (2 * (1 - pB t))) * pB t) * dStrip_dpB n m t (pB t)) =
        t * dStrip_dpA n m t (pB t) -
        ((2 - pB t) / (2 * (1 - pB t))) * (pB t * dStrip_dpB n m t (pB t)) := by
      have hne_t : t ≠ 0 := ne_of_gt ht0
      field_simp; ring
    nlinarith
  have hle := hanti ⟨le_rfl, hu1.le⟩ ⟨hu1.le, le_rfl⟩ hu1.le
  -- Evaluate `g 1` and `g u`:
  have hg1 : g 1 = stripCrossProb n m 1 (1 - Real.sqrt (1 - u ^ 2 * (2 - u))) := by
    simp [g, pB, K]
  have hgu : g u = stripCrossProb n m u u := by
    have hrad_u : 1 - K / u = (1 - u) ^ 2 := by
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      dsimp [K]; field_simp; ring
    have hpu : pB u = u := by
      dsimp [pB]
      rw [hrad_u, Real.sqrt_sq (by linarith)]
      ring
    simp [g, hpu]
  rwa [hg1, hgu] at hle

end SquareSite.Upper.Checkerboard
