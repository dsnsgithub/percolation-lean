module

public import SquareSite.Core.Base
public import SquareSite.Lower.LocalFactor
public import SquareSite.Lower.Transports
public import SquareSite.Lower.Exploration
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Finite box geometry, hidden column extraction, and exact Bayesian tree-DP along the
DFS exploration spine.

Every completed majority subtree yields a factor vector `w : Parent → ℝ` satisfying
`ValidMajVal w` (`w .strong = w .both > 0` and `1/5 * w .both ≤ w .weak ≤ w .both`), and
every completed minority subtree satisfies `ValidMinVal w` (`w .weak = w .both > 0` and
`1/5 * w .both ≤ w .strong ≤ w .both`). Folding active frames preserves exact linearity of
the prefix likelihood (`spineSummary_eq`) and keeps every node input parameter `v` inside
`[inputFloor m tunedSettings, 1]`. -/

@[expose] public section

namespace SquareSite.Comparison.Posterior

open Finset Local

/-! ### Finite domain `boxR` and hidden layer-column extraction -/

/-- The finite spatial box excluding the origin, containing all sites touched in `n + 1` steps. -/
def boxR (n : ℕ) : Finset Site :=
  ((Finset.Icc (-(n + 2 : ℤ)) (n + 2)) ×ˢ (Finset.Icc (-(n + 2 : ℤ)) (n + 2))).erase (0, 0)

/-- The finite two-layer domain paired with `boxR n`. -/
def layerBoxR (n : ℕ) : Finset LayerSite :=
  boxR n ×ˢ (Finset.univ : Finset (Fin 2))

theorem not_origin_mem_boxR (n : ℕ) : (0, 0) ∉ boxR n :=
  notMem_erase _ _

theorem rootDirsSet_subset_boxR (n : ℕ) : rootDirsSet ⊆ boxR n := by
  intro z hz
  simp only [rootDirsSet, mem_insert, mem_singleton] at hz
  simp only [boxR, mem_erase, mem_product, mem_Icc]
  rcases hz with rfl | rfl | rfl | rfl <;> refine ⟨by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem mem_boxR_of_abs {n k : ℕ} {z : Site} (hk : k ≤ n) (hz0 : z ≠ (0, 0))
    (hz : z.1.natAbs + z.2.natAbs ≤ k + 2) : z ∈ boxR n := by
  simp only [boxR, mem_erase, mem_product, mem_Icc]
  refine ⟨hz0, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Extract the upper/lower open-site column `(upper = layer 1, lower = layer 0)` at `z` from a layer mask `η`. -/
def colAt (η : Finset LayerSite) (z : Site) : Column :=
  (decide ((z, 1) ∈ η), decide ((z, 0) ∈ η))

/-- Recover the unique nonzero parent state corresponding to a non-empty column `c`. -/
def colParent (o : Bool) (c : Column) : Parent :=
  if c = (true, true) then .both
  else if c = parentColumn .strong o then .strong
  else .weak

theorem parentColumn_colParent {o : Bool} {c : Column} (hc : c ≠ (false, false)) :
    parentColumn (colParent o c) o = c := by
  rcases c with ⟨b1, b2⟩
  cases o <;> cases b1 <;> cases b2 <;> simp_all [colParent, parentColumn]

theorem parentColumn_injective (o : Bool) : Function.Injective (fun a ↦ parentColumn a o) := by
  intro a b hab
  cases a <;> cases b <;> cases o <;> simp_all [parentColumn]

theorem parentColumn_ne_false (a : Parent) (o : Bool) : parentColumn a o ≠ (false, false) := by
  cases a <;> cases o <;> simp [parentColumn]

theorem prodMass_layer_eq (R : Finset Site) (η : Finset LayerSite) :
    History.prodMass (1 - (q₀Rat : ℝ)) (R ×ˢ (Finset.univ : Finset (Fin 2))) η =
      ∏ z ∈ R, (columnMass q₀Rat (colAt η z) : ℝ) := by
  unfold History.prodMass
  rw [Finset.prod_product]
  refine prod_congr rfl fun z _ ↦ ?_
  rw [Fin.prod_univ_two]
  unfold colAt columnMass
  by_cases h0 : (z, (0 : Fin 2)) ∈ η <;> by_cases h1 : (z, (1 : Fin 2)) ∈ η <;>
    simp [h0, h1, mul_comm]

theorem colAt_union_of_not_mem {η₁ η₂ : Finset LayerSite} {z : Site}
    (h0 : (z, (0 : Fin 2)) ∉ η₂) (h1 : (z, (1 : Fin 2)) ∉ η₂) :
    colAt (η₁ ∪ η₂) z = colAt η₁ z := by
  simp [colAt, h0, h1]

/-! ### Bayesian node priors and child-lift operators -/

/-- Exact normalized incoming prior `[q₀, q₀v, 1-q₀] / (1 + q₀v)` on `{weak, strong, both}`. -/
noncomputable def prior (v : ℝ) (a : Parent) : ℝ :=
  (match a with
  | .weak => (q₀Rat : ℝ)
  | .strong => (q₀Rat : ℝ) * v
  | .both => 1 - (q₀Rat : ℝ)) / (1 + (q₀Rat : ℝ) * v)

/-- Expected value of `g : Parent → ℝ` under `prior v`. -/
noncomputable def sumPrior (v : ℝ) (g : Parent → ℝ) : ℝ :=
  prior v .weak * g .weak + prior v .strong * g .strong + prior v .both * g .both

theorem prior_nonneg {v : ℝ} (hv : 0 ≤ v) (a : Parent) : 0 ≤ prior v a := by
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hq1 : (q₀Rat : ℝ) ≤ 1 := by norm_num [q₀Rat]
  have hd : 0 < 1 + (q₀Rat : ℝ) * v := by positivity
  cases a <;> simp only [prior] <;> apply div_nonneg <;> linarith [mul_nonneg hq0 hv]

theorem sumPrior_const (c : ℝ) {v : ℝ} (hv : 0 ≤ v) : sumPrior v (fun _ ↦ c) = c := by
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hd : 1 + (q₀Rat : ℝ) * v ≠ 0 := by positivity
  unfold sumPrior prior
  field_simp [hd]
  ring

theorem sumPrior_add (v : ℝ) (g₁ g₂ : Parent → ℝ) :
    sumPrior v (fun a ↦ g₁ a + g₂ a) = sumPrior v g₁ + sumPrior v g₂ := by
  unfold sumPrior; ring

theorem sumPrior_mul_left (v c : ℝ) (g : Parent → ℝ) :
    sumPrior v (fun a ↦ c * g a) = c * sumPrior v g := by
  unfold sumPrior; ring

theorem sumPrior_nonneg {v : ℝ} (hv : 0 ≤ v) {g : Parent → ℝ} (hg : ∀ a, 0 ≤ g a) :
    0 ≤ sumPrior v g := by
  unfold sumPrior
  exact add_nonneg (add_nonneg (mul_nonneg (prior_nonneg hv _) (hg _))
    (mul_nonneg (prior_nonneg hv _) (hg _))) (mul_nonneg (prior_nonneg hv _) (hg _))

/-- Weight vector induced on a parent `a_p` by integrating out a majority child subtree `sub`. -/
noncomputable def majEdgeLift (a_p : Parent) (sub : Parent → ℝ) : ℝ :=
  (1 - (q₀Rat : ℝ)) * (
    (q₀Rat : ℝ) * sub .weak +
    (if a_p = .weak then 0 else (q₀Rat : ℝ) * sub .strong) +
    (1 - (q₀Rat : ℝ)) * sub .both)

/-- Weight vector induced on a parent `a_p` by integrating out the minority child subtree `sub`
with retention parameter `h`. -/
noncomputable def minEdgeLift (h : ℝ) (a_p : Parent) (sub : Parent → ℝ) : ℝ :=
  (1 - (q₀Rat : ℝ)) * (
    (q₀Rat : ℝ) * sub .weak +
    (if a_p = .strong then 0 else (q₀Rat : ℝ) * h * sub .strong) +
    (1 - (q₀Rat : ℝ)) * sub .both)

theorem majEdgeLift_eq_sum (a_p : Parent) (o : Bool) (sub : Parent → ℝ) :
    majEdgeLift a_p sub =
      ∑ a_c ∈ ({.weak, .strong, .both} : Finset Parent),
        (columnMass q₀Rat (parentColumn a_c o) : ℝ) * (parentEdge false 1 a_p a_c : ℝ) * sub a_c := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hw := congrArg ((↑) : ℚ → ℝ) (columnMass_parentColumn q₀Rat .weak o)
  have hs := congrArg ((↑) : ℚ → ℝ) (columnMass_parentColumn q₀Rat .strong o)
  have hb := congrArg ((↑) : ℚ → ℝ) (columnMass_parentColumn q₀Rat .both o)
  push_cast at hw hs hb
  rw [hw, hs, hb]
  cases a_p <;> simp [majEdgeLift, parentEdge] <;> ring

theorem minEdgeLift_eq_sum (h_q : ℚ) (a_p : Parent) (o : Bool) (sub : Parent → ℝ) :
    minEdgeLift (h_q : ℝ) a_p sub =
      ∑ a_c ∈ ({.weak, .strong, .both} : Finset Parent),
        (columnMass q₀Rat (parentColumn a_c (!o)) : ℝ) * (parentEdge true h_q a_p a_c : ℝ) * sub a_c := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hw := congrArg ((↑) : ℚ → ℝ) (columnMass_parentColumn q₀Rat .weak (!o))
  have hs := congrArg ((↑) : ℚ → ℝ) (columnMass_parentColumn q₀Rat .strong (!o))
  have hb := congrArg ((↑) : ℚ → ℝ) (columnMass_parentColumn q₀Rat .both (!o))
  push_cast at hw hs hb
  rw [hw, hs, hb]
  cases a_p <;> simp [minEdgeLift, parentEdge] <;> ring

theorem majEdgeLift_const_weak :
    majEdgeLift .weak (fun _ ↦ 1) = (natural q₀Rat .weak : ℝ) := by
  simp only [majEdgeLift, natural]; norm_num [q₀Rat]

theorem majEdgeLift_const_strong :
    majEdgeLift .strong (fun _ ↦ 1) = (natural q₀Rat .strong : ℝ) := by
  simp only [majEdgeLift, natural]; norm_num [q₀Rat]

theorem majEdgeLift_const_both :
    majEdgeLift .both (fun _ ↦ 1) = (natural q₀Rat .both : ℝ) := by
  simp only [majEdgeLift, natural]; norm_num [q₀Rat]

/-! ### Completed-subtree invariants (`ValidMajVal`, `ValidMinVal`) -/

/-- Structural invariant on the parent-indexed weight vector returned by a completed majority child. -/
structure ValidMajVal (w : Parent → ℝ) : Prop where
  pos_both : 0 < w .both
  strong_eq : w .strong = w .both
  lo : (1 / 5 : ℝ) * w .both ≤ w .weak
  hi : w .weak ≤ w .both

/-- Structural invariant on the parent-indexed weight vector returned by a completed minority child. -/
structure ValidMinVal (w : Parent → ℝ) : Prop where
  pos_both : 0 < w .both
  weak_eq : w .weak = w .both
  lo : (1 / 5 : ℝ) * w .both ≤ w .strong
  hi : w .strong ≤ w .both

theorem validMaj_nonneg {w : Parent → ℝ} (hw : ValidMajVal w) (a : Parent) : 0 ≤ w a := by
  cases a
  · exact le_trans (mul_nonneg (by norm_num) hw.pos_both.le) hw.lo
  · rw [hw.strong_eq]; exact hw.pos_both.le
  · exact hw.pos_both.le

theorem validMin_nonneg {w : Parent → ℝ} (hw : ValidMinVal w) (a : Parent) : 0 ≤ w a := by
  cases a
  · rw [hw.weak_eq]; exact hw.pos_both.le
  · exact le_trans (mul_nonneg (by norm_num) hw.pos_both.le) hw.lo
  · exact hw.pos_both.le

theorem validMaj_const : ValidMajVal (fun a ↦ majEdgeLift a (fun _ ↦ 1)) := by
  refine ⟨?_, rfl, ?_, ?_⟩ <;> simp only [majEdgeLift] <;> norm_num [q₀Rat]

theorem validMin_const (h : ℝ) (hh0 : 1 / 5 ≤ h) (hh1 : h ≤ 1) :
    ValidMinVal (fun a ↦ minEdgeLift h a (fun _ ↦ 1)) := by
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hq1 : (q₀Rat : ℝ) < 1 := by norm_num [q₀Rat]
  have h1mq : (0 : ℝ) < 1 - q₀Rat := sub_pos.mpr hq1
  refine ⟨by simp [minEdgeLift]; positivity, rfl, ?_, ?_⟩
  · simp only [minEdgeLift, reduceCtorEq, ↓reduceIte, mul_one]
    have hq_unexp : (q₀Rat : ℝ) * h ≤ 4 * (1 : ℝ) := by nlinarith [show (q₀Rat : ℝ) < 1 from hq1]
    nlinarith [show (1 / 5 : ℝ) * ((q₀Rat : ℝ) + (q₀Rat : ℝ) * h + (1 - q₀Rat)) ≤
      (q₀Rat : ℝ) + (1 - q₀Rat) from by norm_num [q₀Rat] at *; nlinarith]
  · simp only [minEdgeLift, reduceCtorEq, ↓reduceIte, mul_one]
    nlinarith [mul_nonneg hq0 (le_trans (by norm_num) hh0)]

theorem validMaj_prod {ws : List (Parent → ℝ)} (hws : ∀ w ∈ ws, ValidMajVal w) :
    ∃ C P : ℝ, 0 < C ∧ (1 / 5 : ℝ) ^ ws.length ≤ P ∧ P ≤ 1 ∧
      ((ws.map (· .weak)).prod = C * P) ∧
      ((ws.map (· .strong)).prod = C) ∧
      ((ws.map (· .both)).prod = C) := by
  induction ws with
  | nil =>
    exact ⟨1, 1, by norm_num, by norm_num, le_rfl, by simp, by simp, by simp⟩
  | cons w ws ih =>
    have hw := hws w (List.mem_cons_self)
    obtain ⟨C, P, hC, hP0, hP1, hwW, hwS, hwC⟩ := ih fun u hu ↦ hws u (List.mem_cons_of_mem _ hu)
    refine ⟨w .both * C, (w .weak / w .both) * P, mul_pos hw.pos_both hC, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, pow_succ']
      refine mul_le_mul ?_ hP0 (by positivity) ?_
      · exact (le_div_iff₀ hw.pos_both).mpr hw.lo
      · exact div_nonneg (validMaj_nonneg hw .weak) hw.pos_both.le
    · calc
        (w .weak / w .both) * P ≤ 1 * 1 :=
          mul_le_mul ((div_le_one hw.pos_both).mpr hw.hi) hP1
            (le_trans (by positivity) hP0) (by norm_num)
        _ = 1 := one_mul 1
    · simp only [List.map_cons, List.prod_cons, hwW]
      field_simp [hw.pos_both.ne']
    · simp only [List.map_cons, List.prod_cons, hwS, hw.strong_eq]
    · simp only [List.map_cons, List.prod_cons, hwC]

theorem recordFactor_nonneg_real {s : Shape} (hs : s ∈ shapes) {y : Mask} (hy : y ∈ s.masks)
    (a : Parent) :
    0 ≤ (recordFactor q₀Rat (retention h₀Rat s.majority (successes s y)) s.majority (successes s y)
      (minorityBit s y) a tunedSettings : ℝ) := by
  have ha : a ∈ ({.weak, .strong, .both} : Finset Parent) := by cases a <;> decide
  exact_mod_cast tuned_recordFactor_nonneg s hs y hy a ha

theorem base_ratio_pos {s : Shape} (hs : s ∈ shapes) {y : Mask} (hy : y ∈ s.masks)
    {P : ℝ} (hP : (1 / 5 : ℝ) ^ successes s y ≤ P) :
    0 < (1 - (q₀Rat : ℝ)) * (recordFactor q₀Rat (retention h₀Rat s.majority (successes s y))
        s.majority (successes s y) (minorityBit s y) .both tunedSettings : ℝ) +
      (q₀Rat : ℝ) * (recordFactor q₀Rat (retention h₀Rat s.majority (successes s y))
        s.majority (successes s y) (minorityBit s y) .weak tunedSettings : ℝ) * P := by
  let j := successes s y
  let b := minorityBit s y
  let h := retention h₀Rat s.majority j
  let L := fun a ↦ recordFactor q₀Rat h s.majority j b a tunedSettings
  have hrt := ((Local.tuned_rule_passes.2.2).2 s hs).1 y hy
  have t1 : (1 - 1 / 5 : ℝ) * ((1 - (q₀Rat : ℝ)) * (L .both : ℝ) + (q₀Rat : ℝ) * (L .weak : ℝ) * (1 / 5 : ℝ) ^ j) >
      (1 / 5 : ℝ) * (q₀Rat : ℝ) * (L .strong : ℝ) := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr hrt.1
    push_cast [q₀Rat] at hq
    simpa [q₀Rat, j, b, h, L] using hq
  have hS : 0 ≤ (L .strong : ℝ) := recordFactor_nonneg_real hs hy .strong
  have hW : 0 ≤ (L .weak : ℝ) := recordFactor_nonneg_real hs hy .weak
  have hq : 0 ≤ (q₀Rat : ℝ) := by norm_num [q₀Rat]
  have hB0 : 0 < (1 - (q₀Rat : ℝ)) * (L .both : ℝ) + (q₀Rat : ℝ) * (L .weak : ℝ) * (1 / 5 : ℝ) ^ j := by
    nlinarith [mul_nonneg hq hS]
  have hmono : (q₀Rat : ℝ) * (L .weak : ℝ) * (1 / 5 : ℝ) ^ j ≤ (q₀Rat : ℝ) * (L .weak : ℝ) * P :=
    mul_le_mul_of_nonneg_left hP (mul_nonneg hq hW)
  dsimp only [j, b, h, L] at hB0 hmono
  exact lt_of_lt_of_le hB0 (by linarith)

theorem maj_ratio_pos {s : Shape} (hs : s ∈ shapes) {y : Mask} (hy : y ∈ s.masks)
    (hj : 0 < successes s y) {v : ℝ} (hv : (inputFloor s.majority tunedSettings : ℝ) ≤ v) :
    let h := retention h₀Rat s.majority (successes s y)
    let w : ℝ := if minorityBit s y = some true then 1 / (1 + (h : ℝ) * (q₀Rat : ℝ)) else 1
    0 < (1 - (q₀Rat : ℝ)) * (recordFactor q₀Rat h s.majority (successes s y)
        (minorityBit s y) .both tunedSettings : ℝ) +
      (q₀Rat : ℝ) * (recordFactor q₀Rat h s.majority (successes s y)
        (minorityBit s y) .strong tunedSettings : ℝ) * v * w := by
  intro h w
  let j := successes s y
  let b := minorityBit s y
  let L := fun a ↦ recordFactor q₀Rat h s.majority j b a tunedSettings
  have hrt := ((Local.tuned_rule_passes.2.2).2 s hs).1 y hy
  have hW : 0 ≤ (L .weak : ℝ) := recordFactor_nonneg_real hs hy .weak
  have hS : 0 ≤ (L .strong : ℝ) := recordFactor_nonneg_real hs hy .strong
  have hq : 0 ≤ (q₀Rat : ℝ) := by norm_num [q₀Rat]
  have hh0 : 0 ≤ (h : ℝ) := by unfold h retention; split_ifs <;> norm_num [h₀Rat]
  have hw0 : 0 ≤ w := by dsimp [w]; split_ifs <;> positivity
  have hZ0 : (0 : ℝ) ≤ tunedSettings.sameFloor := by norm_num [tunedSettings]
  have hZ1 : (0 : ℝ) < 1 - tunedSettings.sameFloor := by norm_num [tunedSettings]
  have hrhs : 0 ≤ (tunedSettings.sameFloor : ℝ) * (q₀Rat : ℝ) * (L .weak : ℝ) :=
    mul_nonneg (mul_nonneg hZ0 hq) hW
  have hbase : 0 < (1 - (q₀Rat : ℝ)) * (L .both : ℝ) +
      (q₀Rat : ℝ) * (L .strong : ℝ) * (inputFloor s.majority tunedSettings : ℝ) * w := by
    have h3' : ((tunedSettings.sameFloor : ℝ) * (q₀Rat : ℝ) * (L .weak : ℝ) <
        (1 - (tunedSettings.sameFloor : ℝ)) * ((1 - (q₀Rat : ℝ)) * (L .both : ℝ) +
          (q₀Rat : ℝ) * (L .strong : ℝ) * (inputFloor s.majority tunedSettings : ℝ) * w)) := by
      dsimp only [j, b, h, L, w]
      have hq' := (Rat.cast_lt (K := ℝ)).mpr (hrt.2.2 hj)
      split_ifs at hq' ⊢ <;> push_cast [q₀Rat] at hq' ⊢ <;> exact hq'
    nlinarith
  have hmono : (q₀Rat : ℝ) * (L .strong : ℝ) * (inputFloor s.majority tunedSettings : ℝ) * w ≤
      (q₀Rat : ℝ) * (L .strong : ℝ) * v * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (mul_nonneg hq hS)) hw0
  dsimp only [j, b, h, L, w] at hbase hmono
  dsimp only [h, w]
  exact lt_of_lt_of_le hbase (by linarith)

theorem validMaj_step {s : Shape} (hs : s ∈ shapes) {y : Mask} (hy : y ∈ s.masks)
    {ws : List (Parent → ℝ)} (hlen : ws.length = successes s y)
    (hws : ∀ w ∈ ws, ValidMajVal w) {minW : Parent → ℝ} (hmin : ValidMinVal minW) :
    let h := retention h₀Rat s.majority (successes s y)
    let sub : Parent → ℝ := fun a ↦
      (recordFactor q₀Rat h s.majority (successes s y) (minorityBit s y) a tunedSettings : ℝ) *
      (ws.map (· a)).prod * minW a
    ValidMajVal (fun a_p ↦ majEdgeLift a_p sub) := by
  intro h sub
  obtain ⟨Cm, P, hCm, hP0, hP1, hwW, hwS, hwC⟩ := validMaj_prod hws
  rw [hlen] at hP0
  have hmin0 := hmin.pos_both
  let C := Cm * minW .both
  have hC : 0 < C := mul_pos hCm hmin0
  let t := minW .strong / minW .both
  have ht0 : 0 ≤ t := div_nonneg (validMin_nonneg hmin .strong) hmin0.le
  have ht1 : t ≤ 1 := (div_le_one hmin0).mpr hmin.hi
  let L := fun a ↦ (recordFactor q₀Rat h s.majority (successes s y) (minorityBit s y) a tunedSettings : ℝ)
  have hsubW : sub .weak = C * (L .weak * P) := by
    simp only [sub, L, C, hwW, hmin.weak_eq]; ring
  have hsubS : sub .strong = C * (L .strong * t) := by
    simp only [sub, L, C, hwS, t]
    field_simp [hmin0.ne']
  have hsubC : sub .both = C * L .both := by
    simp only [sub, L, C, hwC]; ring
  have hstep := (tuned_induction_steps s hs y hy).1 P t 1 hP0 ht0 ht1 zero_le_one le_rfl
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hq1 : (0 : ℝ) < 1 - q₀Rat := by norm_num [q₀Rat]
  have hS0 : 0 ≤ L .strong := recordFactor_nonneg_real hs hy .strong
  have hbasePos : 0 < (1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P :=
    base_ratio_pos hs hy hP0
  have hboth_eq : majEdgeLift .both sub =
      (1 - (q₀Rat : ℝ)) * C * (((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) +
        (q₀Rat : ℝ) * 1 * L .strong * t) := by
    simp only [majEdgeLift, reduceCtorEq, ↓reduceIte, hsubW, hsubS, hsubC]; ring
  have hweak_eq : majEdgeLift .weak sub =
      (1 - (q₀Rat : ℝ)) * C * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) := by
    simp only [majEdgeLift, ↓reduceIte, hsubW, hsubC]; ring
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [hboth_eq]
    have hnn : 0 ≤ (q₀Rat : ℝ) * 1 * L .strong * t := by positivity
    exact mul_pos (mul_pos hq1 hC) (by linarith)
  · rw [hboth_eq, hweak_eq]
    have hm : 0 ≤ (1 - (q₀Rat : ℝ)) * C := mul_nonneg hq1.le hC.le
    calc
      1 / 5 * ((1 - (q₀Rat : ℝ)) * C * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P +
          (q₀Rat : ℝ) * 1 * L .strong * t)) =
          (1 - (q₀Rat : ℝ)) * C * (1 / 5 * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P +
            (q₀Rat : ℝ) * 1 * L .strong * t)) := by ring
      _ ≤ (1 - (q₀Rat : ℝ)) * C * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) :=
          mul_le_mul_of_nonneg_left (by simpa [q₀Rat, L, h] using hstep) hm
  · rw [hboth_eq, hweak_eq]
    have hm : 0 ≤ (1 - (q₀Rat : ℝ)) * C := mul_nonneg hq1.le hC.le
    have hnn : 0 ≤ (q₀Rat : ℝ) * 1 * L .strong * t := by positivity
    nlinarith

theorem validMin_step {s : Shape} (hs : s ∈ shapes) {y : Mask} (hy : y ∈ s.masks)
    {ws : List (Parent → ℝ)} (hlen : ws.length = successes s y)
    (hws : ∀ w ∈ ws, ValidMajVal w) {minW : Parent → ℝ} (hmin : ValidMinVal minW)
    (h_par : ℝ) (hh0 : 0 ≤ h_par) (hh1 : h_par ≤ 1) :
    let h := retention h₀Rat s.majority (successes s y)
    let sub : Parent → ℝ := fun a ↦
      (recordFactor q₀Rat h s.majority (successes s y) (minorityBit s y) a tunedSettings : ℝ) *
      (ws.map (· a)).prod * minW a
    ValidMinVal (fun a_p ↦ minEdgeLift h_par a_p sub) := by
  intro h sub
  obtain ⟨Cm, P, hCm, hP0, hP1, hwW, hwS, hwC⟩ := validMaj_prod hws
  rw [hlen] at hP0
  have hmin0 := hmin.pos_both
  let C := Cm * minW .both
  have hC : 0 < C := mul_pos hCm hmin0
  let t := minW .strong / minW .both
  have ht0 : 0 ≤ t := div_nonneg (validMin_nonneg hmin .strong) hmin0.le
  have ht1 : t ≤ 1 := (div_le_one hmin0).mpr hmin.hi
  let L := fun a ↦ (recordFactor q₀Rat h s.majority (successes s y) (minorityBit s y) a tunedSettings : ℝ)
  have hsubW : sub .weak = C * (L .weak * P) := by
    simp only [sub, L, C, hwW, hmin.weak_eq]; ring
  have hsubS : sub .strong = C * (L .strong * t) := by
    simp only [sub, L, C, hwS, t]
    field_simp [hmin0.ne']
  have hsubC : sub .both = C * L .both := by
    simp only [sub, L, C, hwC]; ring
  have hstep := (tuned_induction_steps s hs y hy).1 P t h_par hP0 ht0 ht1 hh0 hh1
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hq1 : (0 : ℝ) < 1 - q₀Rat := by norm_num [q₀Rat]
  have hS0 : 0 ≤ L .strong := recordFactor_nonneg_real hs hy .strong
  have hbasePos : 0 < (1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P :=
    base_ratio_pos hs hy hP0
  have hboth_eq : minEdgeLift h_par .both sub =
      (1 - (q₀Rat : ℝ)) * C * (((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) +
        (q₀Rat : ℝ) * h_par * L .strong * t) := by
    simp only [minEdgeLift, reduceCtorEq, ↓reduceIte, hsubW, hsubS, hsubC]; ring
  have hstrong_eq : minEdgeLift h_par .strong sub =
      (1 - (q₀Rat : ℝ)) * C * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) := by
    simp only [minEdgeLift, ↓reduceIte, hsubW, hsubC]; ring
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [hboth_eq]
    have hnn : 0 ≤ (q₀Rat : ℝ) * h_par * L .strong * t := by positivity
    exact mul_pos (mul_pos hq1 hC) (by linarith)
  · rw [hboth_eq, hstrong_eq]
    have hm : 0 ≤ (1 - (q₀Rat : ℝ)) * C := mul_nonneg hq1.le hC.le
    calc
      1 / 5 * ((1 - (q₀Rat : ℝ)) * C * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P +
          (q₀Rat : ℝ) * h_par * L .strong * t)) =
          (1 - (q₀Rat : ℝ)) * C * (1 / 5 * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P +
            (q₀Rat : ℝ) * h_par * L .strong * t)) := by ring
      _ ≤ (1 - (q₀Rat : ℝ)) * C * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) :=
          mul_le_mul_of_nonneg_left (by simpa [q₀Rat, L, h] using hstep) hm
  · rw [hboth_eq, hstrong_eq]
    have hm : 0 ≤ (1 - (q₀Rat : ℝ)) * C := mul_nonneg hq1.le hC.le
    have hnn : 0 ≤ (q₀Rat : ℝ) * h_par * L .strong * t := by positivity
    nlinarith

/-! ### Active DFS frames, `observedMass` identities, and `Spine` -/

/-- One active ancestor along the DFS spine. When `doneMaj.length < successes shape y`, the
currently running child is the `(doneMaj.length)`-th majority child; otherwise it is the
minority child (in which case `minorityBit shape y = some true`). -/
structure Frame where
  shape : Local.Shape
  y : Local.Mask
  v : ℝ
  doneMaj : List (Parent → ℝ)

def Frame.inMaj (f : Frame) : Bool :=
  decide (f.doneMaj.length < successes f.shape f.y)

def Frame.remMajCount (f : Frame) : ℕ :=
  successes f.shape f.y - 1 - f.doneMaj.length

/-- Structural invariant on a frame along the spine. -/
structure FrameInv (f : Frame) : Prop where
  hs : f.shape ∈ shapes
  hy : f.y ∈ f.shape.masks
  hv_lo : (inputFloor f.shape.majority tunedSettings : ℝ) ≤ f.v
  hv_hi : f.v ≤ 1
  hd_len : f.doneMaj.length ≤ successes f.shape f.y
  hd_valid : ∀ w ∈ f.doneMaj, ValidMajVal w
  h_min_if : f.doneMaj.length = successes f.shape f.y → minorityBit f.shape f.y = some true

/-- Unexpanded node factor matching `maskMass`. -/
noncomputable def baseNodeFactor (s : Shape) (y : Mask) (a : Parent) : ℝ :=
  let h := retention h₀Rat s.majority (successes s y)
  (recordFactor q₀Rat h s.majority (successes s y) (minorityBit s y) a tunedSettings : ℝ) *
    (majEdgeLift a (fun _ ↦ 1)) ^ (successes s y) *
    (if minorityBit s y = some true then minEdgeLift (h : ℝ) a (fun _ ↦ 1) else 1)

theorem sumPrior_baseNodeFactor (s : Shape) (y : Mask) (v : ℝ) :
    sumPrior v (baseNodeFactor s y) = observedMass q₀Rat h₀Rat s v y tunedSettings := by
  have hb_eq : ∀ a : Parent, baseNodeFactor s y a = (maskMass q₀Rat h₀Rat s y a tunedSettings : ℝ) := by
    intro a
    cases a <;>
      simp only [baseNodeFactor, maskMass, majEdgeLift, minEdgeLift, natural,
        ↓reduceIte, reduceCtorEq, mul_one] <;>
      split_ifs <;>
      push_cast [q₀Rat] <;>
      ring
  unfold sumPrior prior observedMass recordBase recordSlope
  rw [hb_eq .weak, hb_eq .strong, hb_eq .both]
  have h44 : (1 : ℝ) - (q₀Rat : ℝ) = 4407639 / 10000000 := by norm_num [q₀Rat]
  have h55 : (q₀Rat : ℝ) = 5592361 / 10000000 := by norm_num [q₀Rat]
  rw [h44, h55]
  push_cast
  ring

/-- Parent factor induced by a frame `f` while its active child contributes `cur : Parent → ℝ`. -/
noncomputable def Frame.factor (f : Frame) (cur : Parent → ℝ) (a : Parent) : ℝ :=
  let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
  let recF := (recordFactor q₀Rat h f.shape.majority (successes f.shape f.y)
    (minorityBit f.shape f.y) a tunedSettings : ℝ)
  let doneP := (f.doneMaj.map (· a)).prod
  if f.doneMaj.length < successes f.shape f.y then
    recF * doneP * majEdgeLift a cur * (majEdgeLift a (fun _ ↦ 1)) ^ f.remMajCount *
      (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) a (fun _ ↦ 1) else 1)
  else
    recF * doneP * minEdgeLift (h : ℝ) a cur

/-- The induced input parameter `v` handed by frame `f` to its active child. -/
noncomputable def Frame.childV (f : Frame) : ℝ :=
  let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
  let doneP := fun a ↦ (f.doneMaj.map (· a)).prod
  let recF := fun a ↦ (recordFactor q₀Rat h f.shape.majority (successes f.shape f.y)
    (minorityBit f.shape f.y) a tunedSettings : ℝ)
  if f.doneMaj.length < successes f.shape f.y then
    let W := fun a ↦ prior f.v a * recF a * doneP a * (majEdgeLift a (fun _ ↦ 1)) ^ f.remMajCount *
      (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) a (fun _ ↦ 1) else 1)
    (W .strong + W .both) / (W .weak + W .strong + W .both)
  else
    let W := fun a ↦ prior f.v a * recF a * doneP a
    (h : ℝ) * (W .weak + W .both) / (W .weak + W .strong + W .both)

theorem inputFloor_le_sameFloor (m : ℕ) :
    (inputFloor m tunedSettings : ℝ) ≤ (tunedSettings.sameFloor : ℝ) := by
  exact_mod_cast (by unfold inputFloor tunedSettings; split_ifs <;> norm_num :
    inputFloor m tunedSettings ≤ tunedSettings.sameFloor)

theorem inputFloor_lt_one (m : ℕ) :
    0 ≤ (inputFloor m tunedSettings : ℝ) ∧ (inputFloor m tunedSettings : ℝ) < 1 := by
  have : 0 ≤ inputFloor m tunedSettings ∧ inputFloor m tunedSettings < 1 := by
    unfold inputFloor tunedSettings; split_ifs <;> norm_num
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem Frame.childV_bounds {f : Frame} (hf : FrameInv f) :
    (if f.inMaj then (tunedSettings.sameFloor : ℝ) else 1 / 5) ≤ f.childV ∧ f.childV ≤ 1 := by
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
  have hh1 : (h : ℝ) ≤ 1 := by unfold h retention; split_ifs <;> norm_num [h₀Rat]
  have hv0 : 0 ≤ f.v := le_trans (inputFloor_lt_one _).1 hf.hv_lo
  have hden1 : 0 < 1 + (q₀Rat : ℝ) * f.v := by positivity
  obtain ⟨Cm, P, hCm, hP0, hP1, hwW, hwS, hwC⟩ := validMaj_prod hf.hd_valid
  let L := fun a ↦ (recordFactor q₀Rat h f.shape.majority (successes f.shape f.y)
    (minorityBit f.shape f.y) a tunedSettings : ℝ)
  have hW0 : 0 ≤ L .weak := recordFactor_nonneg_real hf.hs hf.hy .weak
  have hS0 : 0 ≤ L .strong := recordFactor_nonneg_real hf.hs hf.hy .strong
  by_cases him : f.doneMaj.length < successes f.shape f.y
  · have hinM : f.inMaj = true := decide_eq_true him
    simp only [Frame.childV, him, hinM, ↓reduceIte]
    let uW : ℝ := (1 - (q₀Rat : ℝ)) / (1 - (q₀Rat : ℝ) ^ 2)
    have huW0 : 0 ≤ uW := by unfold uW; norm_num [q₀Rat]
    have huW1 : uW ≤ 1 := by unfold uW; norm_num [q₀Rat]
    have hmajW : majEdgeLift .weak (fun _ ↦ 1) = (1 - (q₀Rat : ℝ) ^ 2) * uW := by
      have hne : (1 : ℝ) - (q₀Rat : ℝ) ^ 2 ≠ 0 := by norm_num [q₀Rat]
      simp only [majEdgeLift, ↓reduceIte, mul_one, uW]
      field_simp [hne]; ring
    have hmajSC : majEdgeLift .strong (fun _ ↦ 1) = (1 - (q₀Rat : ℝ) ^ 2) ∧
        majEdgeLift .both (fun _ ↦ 1) = (1 - (q₀Rat : ℝ) ^ 2) := by
      simp only [majEdgeLift, reduceCtorEq, ↓reduceIte, mul_one]; constructor <;> ring
    let Cmin : ℝ := if minorityBit f.shape f.y = some true then
      (1 - (q₀Rat : ℝ)) * (1 + (h : ℝ) * (q₀Rat : ℝ)) else 1
    let wMin : ℝ := if minorityBit f.shape f.y = some true then
      1 / (1 + (h : ℝ) * (q₀Rat : ℝ)) else 1
    have hminW : (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .weak (fun _ ↦ 1) else 1) = Cmin := by
      dsimp [Cmin]; split_ifs
      · simp only [minEdgeLift, reduceCtorEq, ↓reduceIte, mul_one]; ring
      · rfl
    have hminS : (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .strong (fun _ ↦ 1) else 1) = Cmin * wMin := by
      dsimp [Cmin, wMin]
      split_ifs
      · simp only [minEdgeLift, ↓reduceIte, mul_one]
        have hh_nn : (0 : ℝ) ≤ h := by unfold h retention; split_ifs <;> norm_num [h₀Rat]
        have hpos : 1 + (h : ℝ) * (q₀Rat : ℝ) ≠ 0 := by positivity
        field_simp [hpos]; ring
      · simp
    have hminC : (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .both (fun _ ↦ 1) else 1) = Cmin := by
      dsimp [Cmin]; split_ifs
      · simp only [minEdgeLift, reduceCtorEq, ↓reduceIte, mul_one]; ring
      · rfl
    have hCmin_pos : 0 < Cmin := by
      have hh_nn : (0 : ℝ) ≤ h := by unfold h retention; split_ifs <;> norm_num [h₀Rat]
      have h1mq : (0 : ℝ) < 1 - q₀Rat := by norm_num [q₀Rat]
      dsimp [Cmin]; split_ifs <;> positivity
    let K : ℝ := Cm * (1 - (q₀Rat : ℝ) ^ 2) ^ f.remMajCount * Cmin / (1 + (q₀Rat : ℝ) * f.v)
    have hK : 0 < K := by
      have h1mq2 : (0 : ℝ) < 1 - (q₀Rat : ℝ) ^ 2 := by norm_num [q₀Rat]
      positivity
    let P_tot : ℝ := P * uW ^ f.remMajCount
    have hP_tot0 : 0 ≤ P_tot := mul_nonneg (le_trans (by positivity) hP0) (pow_nonneg huW0 _)
    have hP_tot1 : P_tot ≤ 1 := by
      have hpow1 : uW ^ f.remMajCount ≤ 1 := pow_le_one₀ huW0 huW1
      have h1 : P * uW ^ f.remMajCount ≤ 1 * 1 :=
        mul_le_mul hP1 hpow1 (pow_nonneg huW0 _) zero_le_one
      linarith [h1]
    have hWW : prior f.v .weak * L .weak * (f.doneMaj.map (· .weak)).prod *
        (majEdgeLift .weak (fun _ ↦ 1)) ^ f.remMajCount *
        (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .weak (fun _ ↦ 1) else 1) =
        K * ((q₀Rat : ℝ) * L .weak * P_tot) := by
      rw [hwW, hmajW, hminW]
      simp only [prior, L, K, P_tot, mul_pow]
      ring
    have hWS : prior f.v .strong * L .strong * (f.doneMaj.map (· .strong)).prod *
        (majEdgeLift .strong (fun _ ↦ 1)) ^ f.remMajCount *
        (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .strong (fun _ ↦ 1) else 1) =
        K * ((q₀Rat : ℝ) * L .strong * f.v * wMin) := by
      rw [hwS, hmajSC.1, hminS]
      simp only [prior, L, K]
      ring
    have hWC : prior f.v .both * L .both * (f.doneMaj.map (· .both)).prod *
        (majEdgeLift .both (fun _ ↦ 1)) ^ f.remMajCount *
        (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .both (fun _ ↦ 1) else 1) =
        K * ((1 - (q₀Rat : ℝ)) * L .both) := by
      rw [hwC, hmajSC.2, hminC]
      simp only [prior, L, K]
      ring
    have hj0 : 0 < successes f.shape f.y := Nat.zero_lt_of_lt him
    have hposNum : 0 < (1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .strong * f.v * wMin :=
      maj_ratio_pos hf.hs hf.hy hj0 hf.hv_lo
    have hstep3 := (tuned_induction_steps f.shape hf.hs f.y hf.hy).2.2 hj0 f.v P_tot hf.hv_lo hP_tot0 hP_tot1
    have hW_nn : 0 ≤ (q₀Rat : ℝ) * L .weak * P_tot := mul_nonneg (mul_nonneg hq0 hW0) hP_tot0
    rw [hWW, hWS, hWC]
    have hdiv_num : (K * ((q₀Rat : ℝ) * L .strong * f.v * wMin) + K * ((1 - (q₀Rat : ℝ)) * L .both)) /
        (K * ((q₀Rat : ℝ) * L .weak * P_tot) + K * ((q₀Rat : ℝ) * L .strong * f.v * wMin) +
          K * ((1 - (q₀Rat : ℝ)) * L .both)) =
        ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .strong * f.v * wMin) /
        (((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .strong * f.v * wMin) +
          (q₀Rat : ℝ) * L .weak * P_tot) := by
      have hK0 : K ≠ 0 := hK.ne'
      have : K * ((q₀Rat : ℝ) * L .weak * P_tot) + K * ((q₀Rat : ℝ) * L .strong * f.v * wMin) +
          K * ((1 - (q₀Rat : ℝ)) * L .both) =
          K * (((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .strong * f.v * wMin) +
            (q₀Rat : ℝ) * L .weak * P_tot) := by ring
      rw [this]
      field_simp [hK0]
      ring
    rw [hdiv_num]
    refine ⟨(le_div_iff₀ (by linarith)).mpr hstep3, (div_le_one (by linarith)).mpr (by linarith)⟩
  · have hinM : f.inMaj = false := decide_eq_false him
    simp only [Frame.childV, him, hinM, Bool.false_eq_true, ↓reduceIte]
    have hlen : f.doneMaj.length = successes f.shape f.y := Nat.le_antisymm hf.hd_len (Nat.le_of_not_lt him)
    have hmb := hf.h_min_if hlen
    rw [hlen] at hP0
    let K : ℝ := Cm / (1 + (q₀Rat : ℝ) * f.v)
    have hK : 0 < K := div_pos hCm hden1
    have hWW : prior f.v .weak * L .weak * (f.doneMaj.map (· .weak)).prod = K * ((q₀Rat : ℝ) * L .weak * P) := by
      simp only [prior, hwW, K]; ring
    have hWS : prior f.v .strong * L .strong * (f.doneMaj.map (· .strong)).prod = K * ((q₀Rat : ℝ) * L .strong * f.v) := by
      simp only [prior, hwS, K]; ring
    have hWC : prior f.v .both * L .both * (f.doneMaj.map (· .both)).prod = K * ((1 - (q₀Rat : ℝ)) * L .both) := by
      simp only [prior, hwC, K]; ring
    have hbase : 0 < (1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P := base_ratio_pos hf.hs hf.hy hP0
    have hS_nn : 0 ≤ (q₀Rat : ℝ) * L .strong * f.v := mul_nonneg (mul_nonneg hq0 hS0) hv0
    have hstep2 := (tuned_induction_steps f.shape hf.hs f.y hf.hy).2.1 hmb P f.v hP0 hv0 hf.hv_hi
    rw [hWW, hWS, hWC]
    have hdiv_num : (h : ℝ) * (K * ((q₀Rat : ℝ) * L .weak * P) + K * ((1 - (q₀Rat : ℝ)) * L .both)) /
        (K * ((q₀Rat : ℝ) * L .weak * P) + K * ((q₀Rat : ℝ) * L .strong * f.v) + K * ((1 - (q₀Rat : ℝ)) * L .both)) =
        ((h : ℝ) * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P)) /
        (((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) + (q₀Rat : ℝ) * L .strong * f.v) := by
      have : K * ((q₀Rat : ℝ) * L .weak * P) + K * ((q₀Rat : ℝ) * L .strong * f.v) + K * ((1 - (q₀Rat : ℝ)) * L .both) =
          K * (((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) + (q₀Rat : ℝ) * L .strong * f.v) := by ring
      rw [this]
      field_simp [hK.ne']
      ring
    rw [hdiv_num]
    refine ⟨(le_div_iff₀ (by linarith)).mpr hstep2, (div_le_one (by linarith)).mpr ?_⟩
    have hm : (h : ℝ) * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) ≤
        1 * ((1 - (q₀Rat : ℝ)) * L .both + (q₀Rat : ℝ) * L .weak * P) :=
      mul_le_mul_of_nonneg_right hh1 hbase.le
    linarith

private theorem sumPrior_childV_maj (A B C : ℝ) (hA : 0 ≤ A) (hBC : 0 < B + C) (cur : Parent → ℝ) :
    A * majEdgeLift .weak cur + B * majEdgeLift .strong cur + C * majEdgeLift .both cur =
      ((1 - (q₀Rat : ℝ)) * ((A + B + C) + (B + C) * (q₀Rat : ℝ))) *
        sumPrior ((B + C) / (A + B + C)) cur := by
  have hden : 0 < A + B + C := by linarith
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hv0 : 0 ≤ (B + C) / (A + B + C) := div_nonneg hBC.le hden.le
  have hden2 : 1 + (q₀Rat : ℝ) * ((B + C) / (A + B + C)) ≠ 0 := by positivity
  unfold sumPrior prior majEdgeLift
  simp only [↓reduceIte, reduceCtorEq]
  field_simp [hden.ne', hden2]
  ring

private theorem sumPrior_childV_min (A B C h : ℝ) (hh : 0 ≤ h) (hB : 0 ≤ B) (hAC : 0 < A + C)
    (cur : Parent → ℝ) :
    A * minEdgeLift h .weak cur + B * minEdgeLift h .strong cur + C * minEdgeLift h .both cur =
      ((1 - (q₀Rat : ℝ)) * ((A + B + C) + h * (A + C) * (q₀Rat : ℝ))) *
        sumPrior (h * (A + C) / (A + B + C)) cur := by
  have hden : 0 < A + B + C := by linarith
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hv0 : 0 ≤ h * (A + C) / (A + B + C) := by positivity
  have hden2 : 1 + (q₀Rat : ℝ) * (h * (A + C) / (A + B + C)) ≠ 0 := by positivity
  unfold sumPrior prior minEdgeLift
  simp only [↓reduceIte, reduceCtorEq]
  field_simp [hden.ne', hden2]
  ring

theorem Frame.childV_nonneg {f : Frame} (hf : FrameInv f) : 0 ≤ f.childV := by
  have h := f.childV_bounds hf
  split_ifs at h with him
  · exact le_trans (by norm_num [tunedSettings]) h.1
  · exact le_trans (by norm_num) h.1

theorem sumPrior_frame_factor {f : Frame} (hf : FrameInv f) (cur : Parent → ℝ) :
    sumPrior f.v (f.factor cur) =
      sumPrior f.v (f.factor (fun _ ↦ 1)) * sumPrior f.childV cur := by
  let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
  let recF := fun a ↦ (recordFactor q₀Rat h f.shape.majority (successes f.shape f.y)
    (minorityBit f.shape f.y) a tunedSettings : ℝ)
  let doneP := fun a ↦ (f.doneMaj.map (· a)).prod
  have hq0 : (0 : ℝ) ≤ q₀Rat := by norm_num [q₀Rat]
  have hv0 : 0 ≤ f.v := le_trans (inputFloor_lt_one _).1 hf.hv_lo
  obtain ⟨Cm, P, hCm, hP0, _, hwW, hwS, hwC⟩ := validMaj_prod hf.hd_valid
  have hW0 : 0 ≤ recF .weak := recordFactor_nonneg_real hf.hs hf.hy .weak
  have hS0 : 0 ≤ recF .strong := recordFactor_nonneg_real hf.hs hf.hy .strong
  by_cases him : f.doneMaj.length < successes f.shape f.y
  · let W := fun a ↦ prior f.v a * recF a * doneP a * (majEdgeLift a (fun _ ↦ 1)) ^ f.remMajCount *
      (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) a (fun _ ↦ 1) else 1)
    have hfac : ∀ g : Parent → ℝ, sumPrior f.v (f.factor g) =
        W .weak * majEdgeLift .weak g + W .strong * majEdgeLift .strong g + W .both * majEdgeLift .both g := by
      intro g
      simp only [sumPrior, Frame.factor, him, ↓reduceIte, W, recF, doneP, h]
      ring
    have hm1 := validMaj_const
    have hmin1 : ValidMinVal (fun a ↦ if minorityBit f.shape f.y = some true then
        minEdgeLift (h : ℝ) a (fun _ ↦ 1) else 1) := by
      split_ifs
      · apply validMin_const
        · unfold h retention; split_ifs <;> norm_num [h₀Rat]
        · unfold h retention; split_ifs <;> norm_num [h₀Rat]
      · exact ⟨by norm_num, rfl, by norm_num, le_rfl⟩
    have hP_nn : 0 ≤ P := le_trans (by positivity) hP0
    have hW_nn : 0 ≤ W .weak :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (prior_nonneg hv0 _) hW0)
        (by rw [show doneP .weak = Cm * P from hwW]; positivity))
        (pow_nonneg (validMaj_nonneg hm1 _) _)) (validMin_nonneg hmin1 _)
    have hWS_nn : 0 ≤ W .strong :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (prior_nonneg hv0 _) hS0)
        (by rw [show doneP .strong = Cm from hwS]; positivity))
        (pow_nonneg (validMaj_nonneg hm1 _) _)) (validMin_nonneg hmin1 _)
    have hWC_pos : 0 < W .strong + W .both := by
      have hj0 : 0 < successes f.shape f.y := Nat.zero_lt_of_lt him
      have hden1 : 0 < 1 + (q₀Rat : ℝ) * f.v := by positivity
      let uW : ℝ := (1 - (q₀Rat : ℝ)) / (1 - (q₀Rat : ℝ) ^ 2)
      let Cmin : ℝ := if minorityBit f.shape f.y = some true then
        (1 - (q₀Rat : ℝ)) * (1 + (h : ℝ) * (q₀Rat : ℝ)) else 1
      let wMin : ℝ := if minorityBit f.shape f.y = some true then
        1 / (1 + (h : ℝ) * (q₀Rat : ℝ)) else 1
      have hCmin : 0 < Cmin := by
        have hh_nn : (0 : ℝ) ≤ h := by unfold h retention; split_ifs <;> norm_num [h₀Rat]
        have h1mq : (0 : ℝ) < 1 - q₀Rat := by norm_num [q₀Rat]
        dsimp [Cmin]; split_ifs <;> positivity
      have hK : 0 < Cm * (1 - (q₀Rat : ℝ) ^ 2) ^ f.remMajCount * Cmin / (1 + (q₀Rat : ℝ) * f.v) := by
        have h1mq2 : (0 : ℝ) < 1 - (q₀Rat : ℝ) ^ 2 := by norm_num [q₀Rat]
        positivity
      have hmajSC : majEdgeLift .strong (fun _ ↦ 1) = (1 - (q₀Rat : ℝ) ^ 2) ∧
          majEdgeLift .both (fun _ ↦ 1) = (1 - (q₀Rat : ℝ) ^ 2) := by
        simp only [majEdgeLift, reduceCtorEq, ↓reduceIte, mul_one]; constructor <;> ring
      have hminS : (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .strong (fun _ ↦ 1) else 1) = Cmin * wMin := by
        dsimp [Cmin, wMin]
        split_ifs
        · simp only [minEdgeLift, ↓reduceIte, mul_one]
          have hh_nn : (0 : ℝ) ≤ h := by unfold h retention; split_ifs <;> norm_num [h₀Rat]
          have hpos : 1 + (h : ℝ) * (q₀Rat : ℝ) ≠ 0 := by positivity
          field_simp [hpos]; ring
        · simp
      have hminC : (if minorityBit f.shape f.y = some true then minEdgeLift (h : ℝ) .both (fun _ ↦ 1) else 1) = Cmin := by
        dsimp [Cmin]; split_ifs
        · simp only [minEdgeLift, reduceCtorEq, ↓reduceIte, mul_one]; ring
        · rfl
      have heqS : W .strong + W .both =
          (Cm * (1 - (q₀Rat : ℝ) ^ 2) ^ f.remMajCount * Cmin / (1 + (q₀Rat : ℝ) * f.v)) *
          ((1 - (q₀Rat : ℝ)) * recF .both + (q₀Rat : ℝ) * recF .strong * f.v * wMin) := by
        dsimp only [W, doneP]
        rw [hwS, hwC, hmajSC.1, hmajSC.2, hminS, hminC]
        simp only [prior]
        ring
      rw [heqS]
      exact mul_pos hK (maj_ratio_pos hf.hs hf.hy hj0 hf.hv_lo)
    have hV_eq : f.childV = (W .strong + W .both) / (W .weak + W .strong + W .both) := by
      simp only [Frame.childV, him, ↓reduceIte, W, recF, doneP, h]
    have hlhs := sumPrior_childV_maj (W .weak) (W .strong) (W .both) hW_nn hWC_pos cur
    have hconst := sumPrior_childV_maj (W .weak) (W .strong) (W .both) hW_nn hWC_pos (fun _ ↦ 1)
    rw [hfac cur, hfac (fun _ ↦ 1), hlhs, hconst, ← hV_eq, sumPrior_const 1 (f.childV_nonneg hf), mul_one]
  · have hlen : f.doneMaj.length = successes f.shape f.y := Nat.le_antisymm hf.hd_len (Nat.le_of_not_lt him)
    rw [hlen] at hP0
    let W := fun a ↦ prior f.v a * recF a * doneP a
    have hfac : ∀ g : Parent → ℝ, sumPrior f.v (f.factor g) =
        W .weak * minEdgeLift (h : ℝ) .weak g + W .strong * minEdgeLift (h : ℝ) .strong g +
          W .both * minEdgeLift (h : ℝ) .both g := by
      intro g
      simp only [sumPrior, Frame.factor, him, ↓reduceIte, W, recF, doneP, h]
      ring
    have hS_nn : 0 ≤ W .strong := by
      have hden1 : 0 < 1 + (q₀Rat : ℝ) * f.v := by positivity
      dsimp only [W, doneP]
      rw [hwS]
      simp only [prior]
      positivity
    have hAC_pos : 0 < W .weak + W .both := by
      have hden1 : 0 < 1 + (q₀Rat : ℝ) * f.v := by positivity
      have heqAC : W .weak + W .both = (Cm / (1 + (q₀Rat : ℝ) * f.v)) *
          ((1 - (q₀Rat : ℝ)) * recF .both + (q₀Rat : ℝ) * recF .weak * P) := by
        dsimp only [W, doneP]
        rw [hwW, hwC]
        simp only [prior]
        ring
      rw [heqAC]
      exact mul_pos (div_pos hCm hden1) (base_ratio_pos hf.hs hf.hy hP0)
    have hh_nn : 0 ≤ (h : ℝ) := by unfold h retention; split_ifs <;> norm_num [h₀Rat]
    have hV_eq : f.childV = (h : ℝ) * (W .weak + W .both) / (W .weak + W .strong + W .both) := by
      simp only [Frame.childV, him, ↓reduceIte, W, recF, doneP, h]
    have hlhs := sumPrior_childV_min (W .weak) (W .strong) (W .both) (h : ℝ) hh_nn hS_nn hAC_pos cur
    have hconst := sumPrior_childV_min (W .weak) (W .strong) (W .both) (h : ℝ) hh_nn hS_nn hAC_pos (fun _ ↦ 1)
    rw [hfac cur, hfac (fun _ ↦ 1), hlhs, hconst, ← hV_eq,
      sumPrior_const 1 (f.childV_nonneg hf), mul_one]

/-- Collapse a stack of active DFS frames onto a root-child factor `cur : Parent → ℝ`. -/
noncomputable def spineLift : List Frame → (Parent → ℝ) → (Parent → ℝ)
  | [], cur => cur
  | f :: fs, cur => spineLift fs (f.factor cur)

/-- Induced `v` parameter at the bottom of the active DFS spine (`1` when directly at a root child). -/
noncomputable def spineV : List Frame → ℝ
  | [] => 1
  | f :: _ => f.childV

/-- Adjacency invariant along the DFS spine: every frame's `f.v` matches its parent frame's
`childV` (or `1` at the root), and every frame satisfies `FrameInv`. -/
def SpineInv : List Frame → Prop
  | [] => True
  | f :: fs => FrameInv f ∧ f.v = spineV fs ∧ SpineInv fs

theorem SpineInv.tail {f : Frame} {fs : List Frame} (h : SpineInv (f :: fs)) : SpineInv fs := h.2.2

theorem spineV_nonneg {sp : List Frame} (hsp : SpineInv sp) : 0 ≤ spineV sp := by
  cases sp with
  | nil => simp [spineV]
  | cons f fs => exact Frame.childV_nonneg hsp.1

theorem sumPrior_spineLift (sp : List Frame) (hsp : SpineInv sp) (cur : Parent → ℝ) :
    sumPrior 1 (spineLift sp cur) =
      sumPrior 1 (spineLift sp (fun _ ↦ 1)) * sumPrior (spineV sp) cur := by
  induction sp generalizing cur with
  | nil =>
    simp only [spineLift, spineV, sumPrior_const 1 zero_le_one, one_mul]
  | cons f fs ih =>
    obtain ⟨hf, hfv, hfs⟩ := hsp
    simp only [spineLift, spineV]
    rw [ih hfs (f.factor cur), ih hfs (f.factor (fun _ ↦ 1)), ← hfv,
      sumPrior_frame_factor hf cur, sumPrior_frame_factor hf (fun _ ↦ 1),
      sumPrior_const 1 (f.childV_nonneg hf), mul_one, mul_assoc]

/-- Fold a completed child subtree factor `sub` into the top frame on the spine, popping all
finished ancestors up toward the root. Returns either `Sum.inl newSpine` (if a next sibling
remains in some ancestor frame) or `Sum.inr rootSub` (when the entire root-child subtree
completes). -/
noncomputable def popDone : List Frame → (Parent → ℝ) → List Frame ⊕ (Parent → ℝ)
  | [], sub => Sum.inr sub
  | f :: fs, sub =>
    let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
    let recF := fun a ↦ (recordFactor q₀Rat h f.shape.majority (successes f.shape f.y)
      (minorityBit f.shape f.y) a tunedSettings : ℝ)
    if f.doneMaj.length < successes f.shape f.y then
      let f' : Frame := ⟨f.shape, f.y, f.v, f.doneMaj ++ [fun a ↦ majEdgeLift a sub]⟩
      if (f'.doneMaj.length < successes f.shape f.y) ∨ minorityBit f.shape f.y = some true then
        Sum.inl (f' :: fs)
      else
        popDone fs (fun a ↦ recF a * (f'.doneMaj.map (· a)).prod)
    else
      popDone fs (fun a ↦ recF a * (f.doneMaj.map (· a)).prod * minEdgeLift (h : ℝ) a sub)

theorem validMaj_append_one {ws : List (Parent → ℝ)} {w : Parent → ℝ}
    (hws : ∀ u ∈ ws, ValidMajVal u) (hw : ValidMajVal w) :
    ∀ u ∈ ws ++ [w], ValidMajVal u := by
  intro u hu
  rw [List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact hws u hu
  · exact hw

/-- Both completed-child lift invariants satisfied by every closed DFS subtree. -/
structure ValidNodeSub (sub : Parent → ℝ) : Prop where
  maj : ValidMajVal (fun a ↦ majEdgeLift a sub)
  min : ∀ h_par : ℝ, 1 / 5 ≤ h_par → h_par ≤ 1 → ValidMinVal (fun a ↦ minEdgeLift h_par a sub)

theorem validNodeSub_one : ValidNodeSub (fun _ ↦ 1) :=
  ⟨validMaj_const, fun h_par hh0 hh1 ↦ validMin_const h_par hh0 hh1⟩

theorem validNodeSub_node {s : Shape} (hs : s ∈ shapes) {y : Mask} (hy : y ∈ s.masks)
    {ws : List (Parent → ℝ)} (hlen : ws.length = successes s y)
    (hws : ∀ w ∈ ws, ValidMajVal w) {minW : Parent → ℝ} (hmin : ValidMinVal minW) :
    let h := retention h₀Rat s.majority (successes s y)
    ValidNodeSub (fun a ↦ (recordFactor q₀Rat h s.majority (successes s y)
      (minorityBit s y) a tunedSettings : ℝ) * (ws.map (· a)).prod * minW a) :=
  ⟨validMaj_step hs hy hlen hws hmin, fun h_par hh0 hh1 ↦
    validMin_step hs hy hlen hws hmin h_par (by linarith) hh1⟩

theorem retention_bounds (m j : ℕ) :
    (1 / 5 : ℝ) ≤ (retention h₀Rat m j : ℝ) ∧ (retention h₀Rat m j : ℝ) ≤ 1 := by
  have hret : (1 / 5 : ℚ) ≤ retention h₀Rat m j ∧ retention h₀Rat m j ≤ 1 := by
    unfold retention; split_ifs <;> norm_num [h₀Rat]
  have h1 := (Rat.cast_le (K := ℝ)).mpr hret.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr hret.2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem popDone_correct (sp : List Frame) (hsp : SpineInv sp) {sub : Parent → ℝ}
    (hsub : ValidNodeSub sub) :
    match popDone sp sub with
    | Sum.inl sp' =>
      SpineInv sp' ∧
      spineLift sp' (fun _ ↦ 1) = spineLift sp sub
    | Sum.inr rootSub =>
      spineLift sp sub = rootSub ∧ ValidNodeSub rootSub := by
  induction sp generalizing sub with
  | nil =>
    simp only [popDone, spineLift]
    exact ⟨trivial, hsub⟩
  | cons f fs ih =>
    obtain ⟨hf, hfv, hfs⟩ := hsp
    let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
    let recF := fun a ↦ (recordFactor q₀Rat h f.shape.majority (successes f.shape f.y)
      (minorityBit f.shape f.y) a tunedSettings : ℝ)
    by_cases him : f.doneMaj.length < successes f.shape f.y
    · let f' : Frame := ⟨f.shape, f.y, f.v, f.doneMaj ++ [fun a ↦ majEdgeLift a sub]⟩
      have hf'_len : f'.doneMaj.length ≤ successes f.shape f.y := by
        simp [f', Nat.succ_le_of_lt him]
      have hf'_valid : ∀ w ∈ f'.doneMaj, ValidMajVal w :=
        validMaj_append_one hf.hd_valid hsub.maj
      have hsub_pop : popDone (f :: fs) sub =
          (if (f'.doneMaj.length < successes f.shape f.y) ∨ minorityBit f.shape f.y = some true then
            Sum.inl (f' :: fs)
          else
            popDone fs (fun a ↦ recF a * (f'.doneMaj.map (· a)).prod)) := by
        simp only [popDone, him, ↓reduceIte, f', h, recF]
      rw [hsub_pop]
      by_cases hmore : f'.doneMaj.length < successes f.shape f.y ∨ minorityBit f.shape f.y = some true
      · simp only [hmore, ↓reduceIte]
        have hf'_inv : FrameInv f' :=
          ⟨hf.hs, hf.hy, hf.hv_lo, hf.hv_hi, hf'_len, hf'_valid, fun heq ↦ by
            rcases hmore with hm | hb
            · dsimp only [f'] at heq hm
              exact absurd heq (Nat.ne_of_lt hm)
            · exact hb⟩
        refine ⟨⟨hf'_inv, hfv, hfs⟩, ?_⟩
        simp only [spineLift]
        congr 1
        funext a
        have hmap_eq : (f'.doneMaj.map (· a)).prod = (f.doneMaj.map (· a)).prod * majEdgeLift a sub := by
          simp [f']
        by_cases hlt' : f'.doneMaj.length < successes f.shape f.y
        · have hrem_succ : f.remMajCount = f'.remMajCount + 1 := by
            dsimp only [Frame.remMajCount, f']
            dsimp only [f'] at hlt'
            rw [List.length_append, List.length_singleton] at hlt' ⊢
            omega
          simp only [Frame.factor, him, hlt', ↓reduceIte, f', hmap_eq, hrem_succ, pow_succ']
          ring
        · have hmb : minorityBit f.shape f.y = some true := by
            rcases hmore with hm | hb
            · exact absurd hm hlt'
            · exact hb
          have hrem0 : f.remMajCount = 0 := by
            dsimp only [Frame.remMajCount]
            dsimp only [f'] at hlt'
            rw [List.length_append, List.length_singleton] at hlt'
            omega
          simp only [Frame.factor, him, hlt', ↓reduceIte, f', hmap_eq, hrem0, pow_zero, mul_one, hmb]
          ring
      · simp only [hmore, ↓reduceIte]
        rw [not_or] at hmore
        have hf'_full : f'.doneMaj.length = successes f.shape f.y :=
          Nat.le_antisymm hf'_len (Nat.le_of_not_lt hmore.1)
        let sub_f : Parent → ℝ := fun a ↦ recF a * (f'.doneMaj.map (· a)).prod
        have hmin1 : ValidMinVal (fun _ ↦ 1) := ⟨by norm_num, rfl, by norm_num, le_rfl⟩
        have hsub_f_ok : ValidNodeSub sub_f := by
          simpa [sub_f, mul_one, recF, h] using validNodeSub_node hf.hs hf.hy hf'_full hf'_valid hmin1
        have hfac_eq : f.factor sub = sub_f := by
          funext a
          have hrem0 : f.remMajCount = 0 := by
            have hnotlt := hmore.1
            dsimp only [f'] at hnotlt
            rw [List.length_append, List.length_singleton] at hnotlt
            dsimp only [Frame.remMajCount]
            omega
          have hmap_eq : (f'.doneMaj.map (· a)).prod = (f.doneMaj.map (· a)).prod * majEdgeLift a sub := by
            simp [f']
          simp only [Frame.factor, him, ↓reduceIte, hrem0, pow_zero, mul_one, hmore.2, sub_f, hmap_eq, recF, h]
          ring
        simpa only [spineLift, hfac_eq] using ih hfs hsub_f_ok
    · simp only [popDone, him, ↓reduceIte]
      have hh := retention_bounds f.shape.majority (successes f.shape f.y)
      have hmin_ok : ValidMinVal (fun a ↦ minEdgeLift (h : ℝ) a sub) := hsub.min (h : ℝ) hh.1 hh.2
      let sub_f : Parent → ℝ := fun a ↦ recF a * (f.doneMaj.map (· a)).prod * minEdgeLift (h : ℝ) a sub
      have hlen : f.doneMaj.length = successes f.shape f.y :=
        Nat.le_antisymm hf.hd_len (Nat.le_of_not_lt him)
      have hsub_f_ok : ValidNodeSub sub_f := validNodeSub_node hf.hs hf.hy hlen hf.hd_valid hmin_ok
      have hfac_eq : f.factor sub = sub_f := by
        funext a
        simp only [Frame.factor, him, ↓reduceIte, sub_f, recF, h]
      simpa only [spineLift, hfac_eq] using ih hfs hsub_f_ok

end SquareSite.Comparison.Posterior
