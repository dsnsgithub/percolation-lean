module

public import SquareSite.Upper.MatchingSharpness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! On the 3×3 matching block every open vertex connects directly to the open
origin. Count each of the 512 masks once, grouped by its number of open sites. -/

public section

open Set
namespace SquareSite.Comparison

@[expose] def matchingBlock : Finset Site := FiniteRange.window 1
private theorem origin_block : (0,0) ∈ matchingBlock := by decide +kernel
private theorem block_size : matchingBlock.card = 9 := by decide +kernel
private theorem adjacent_origin : ∀ z ∈ matchingBlock, z ≠ (0,0) → z ∈ matchingNeighbors (0,0) := by decide +kernel

private def maskExits (a : Finset Site) : ℕ :=
  if (0,0) ∈ a then (FiniteRange.exits matchingNeighbors matchingBlock a).card else 0

private def coefficient (j : ℕ) : ℕ := ∑ a ∈ matchingBlock.powerset with a.card = j, maskExits a

private def coefficients : List ℕ := [0,0,32,204,556,840,760,412,124,16]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem coefficient_values : ∀ i : Fin 10, coefficient i.val = coefficients.getD i.val 0 := by
  decide +kernel

private theorem actual_count (a : Finset Site) (ha : a ⊆ matchingBlock) :
    (FiniteRange.exits matchingNeighbors matchingBlock
      (FiniteRange.inside matchingNeighbors matchingBlock (fun z ↦ decide (z ∈ a)))).card = maskExits a := by
  let o := fun z ↦ decide (z ∈ a)
  by_cases h : (0,0) ∈ a
  · have eq : FiniteRange.inside matchingNeighbors matchingBlock o = a := by
      ext z
      rw [FiniteRange.inside_iff]
      constructor
      · intro hz
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hz.isOpen).2
      · intro hz
        have hr : FiniteRange.Path matchingNeighbors (fun v ↦ decide (v ∈ matchingBlock) && o v) (0,0) :=
          .origin (by simp [o,origin_block,h])
        by_cases he : z=(0,0)
        · exact he ▸ hr
        · exact .step hr (adjacent_origin z (ha hz) he) (by simp [o,ha hz,hz])
    simp [maskExits, h, ← show o = (fun z ↦ decide (z ∈ a)) from rfl, eq]
  · have eq : FiniteRange.inside matchingNeighbors matchingBlock o = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact h (of_decide_eq_true (Bool.and_eq_true_iff.mp ((FiniteRange.inside_iff _ _ _).mp hz).origin_open).2)
    change (FiniteRange.exits matchingNeighbors matchingBlock (FiniteRange.inside matchingNeighbors matchingBlock o)).card = _
    simp [eq, FiniteRange.exits, maskExits, h]

theorem matching_block_cost (p : ℝ) : FiniteRange.potential matchingNeighbors matchingBlock p =
    32*p^2-20*p^3+4*p^4 := by
  have count (a : Finset Site) (ha : a ∈ matchingBlock.powerset) :=
    actual_count a (Finset.mem_powerset.mp ha)
  have range (a : Finset Site) (ha : a ∈ matchingBlock.powerset) : a.card ∈ Finset.range 10 := by
    have le := Finset.card_le_card (Finset.mem_powerset.mp ha)
    rw [block_size] at le
    exact Finset.mem_range.mpr (by omega)
  let f := fun (a : Finset Site) ↦ p^a.card*(1-p)^(9-a.card)*maskExits a
  calc
    _ = ∑ a ∈ matchingBlock.powerset, f a := by
      unfold FiniteRange.potential maskMean
      apply Finset.sum_congr rfl
      intro a ha
      simp only [f, count a ha, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ha), block_size]
    _ = ∑ j ∈ Finset.range 10, ∑ a ∈ matchingBlock.powerset with a.card=j, f a :=
      (Finset.sum_fiberwise_of_maps_to range f).symm
    _ = ∑ j ∈ Finset.range 10, p^j*(1-p)^(9-j)*(coefficients.getD j 0 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← coefficient_values ⟨j,Finset.mem_range.mp hj⟩]
      simp only [coefficient, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      simp [f,(Finset.mem_filter.mp ha).2]
    _ = _ := by
      norm_num [Finset.sum_range_succ, coefficients]
      ring

/-- The first matching block gives an algebraic upper bound on the square-site threshold.
The isolating interval is established by exact rational evaluation. -/
theorem threshold_upper_block_root : ∃! a : ℝ,
    a ∈ Ioo (18768920/100000000 : ℝ) (18768921/100000000) ∧
    32*a^2-20*a^3+4*a^4 = 1 ∧ a ≤ (matchingCritical : ℝ) ∧
    (criticalProbability : ℝ) ≤ 1-a := by
  let f := fun x : ℝ ↦ 32*x^2-20*x^3+4*x^4
  have mono : StrictMonoOn f (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by dsimp [f]; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd : deriv f x = x * (64-60*x+16*x^2) := by
      dsimp [f]
      simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field, deriv_pow_field]
      ring
    rw [hd]
    exact mul_pos hx.1 (by linarith [hx.2, sq_nonneg x])
  have hl : f (18768920/100000000) < 1 := by norm_num [f]
  have hr : 1 < f (18768921/100000000) := by norm_num [f]
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc
    (by norm_num : (18768920/100000000 : ℝ) ≤ 18768921/100000000)
    (f := f) (by dsimp [f]; fun_prop) ⟨hl.le, hr.le⟩
  have hi : a ∈ Ioo (18768920/100000000 : ℝ) (18768921/100000000) :=
    ⟨lt_of_le_of_ne ha.1 (fun h ↦ hl.ne (h ▸ heq)), lt_of_le_of_ne ha.2 (fun h ↦ hr.ne' (h ▸ heq))⟩
  have mem {z : ℝ} (hz : z ∈ Ioo (18768920/100000000 : ℝ) (18768921/100000000)) :
      z ∈ Icc 0 1 := ⟨le_trans (by norm_num) hz.1.le, le_trans hz.2.le (by norm_num)⟩
  have hmatch : a ≤ (matchingCritical : ℝ) := by
    by_contra! h
    obtain ⟨r, hcr, hra⟩ := exists_between h
    let q : unitInterval := ⟨r, matchingCritical.2.1.trans hcr.le, hra.le.trans (mem hi).2⟩
    have hcost : FiniteRange.potential matchingNeighbors matchingBlock (q : ℝ) < 1 := by
      rw [matching_block_cost]
      exact (mono q.2 (mem hi) hra).trans_eq heq
    exact hcr.not_ge (matching_lower_of_test _ origin_block q hcost)
  refine ⟨a, ⟨hi, heq, hmatch, ?_⟩, fun b hb ↦ mono.injOn (mem hb.1) (mem hi) (hb.2.1.trans heq.symm)⟩
  linarith only [hmatch, Duality.critical_sum_upper]

theorem threshold_upper_block : (criticalProbability : ℝ) < 8123108/10000000 := by
  obtain ⟨a, ha, _⟩ := threshold_upper_block_root
  linarith only [ha.1.1, ha.2.2.2]

end SquareSite.Comparison
