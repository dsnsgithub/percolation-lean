module

public import SquareSite.ExitGeometry
public import Mathlib.Probability.Independence.InfinitePi

/-! A finite domain with fewer than one expected exit certifies extinction on the
infinite lattice. The unexplored continuation uses only marks outside the exposed set. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval BigOperators

namespace SquareSite

private def exteriorRanks (f : Finset Site) (x : Site)
    (r : ({z : Site // z ∉ f} → unitInterval)) : Ranks :=
  fun v ↦ if h : x + v ∈ f then 1 else r ⟨x + v, h⟩

private theorem exteriorRanks_measurable (f : Finset Site) (x : Site) :
    Measurable (exteriorRanks f x) := by
  apply Measurable.of_eval
  intro v
  unfold exteriorRanks
  split
  · exact measurable_const
  · exact measurable_pi_apply _

private def exteriorEvent (p : unitInterval) (f : Finset Site) (x : Site) : Set Ranks :=
  (fun (u : Ranks) (v : {z : Site // z ∉ f}) ↦ u v) ⁻¹' (exteriorRanks f x ⁻¹' percolates p)

private theorem residual_subset_exterior (p : unitInterval) (f : Finset Site) (x : Site) :
    {u : Ranks | (remainder (occupiedAt p u) f x).Infinite} ⊆ exteriorEvent p f x := by
  intro u hu
  apply hu.mono
  intro z hz
  apply Reach.mono_occupied (o := fun v ↦ decide (x+v ∉ f) && occupiedAt p u (x+v)) _ hz
  intro v hv
  obtain ⟨hf, ho⟩ := Bool.and_eq_true_iff.mp hv
  have hn := of_decide_eq_true hf
  simpa [occupiedAt, exteriorRanks, hn] using ho

private theorem exterior_mass_le (p : unitInterval) (f : Finset Site) (x : Site) :
    marks.real (exteriorEvent p f x) ≤ theta p := by
  let shift := fun (u : Ranks) (v : Site) ↦ u (x+v)
  have sub : exteriorEvent p f x ⊆ shift ⁻¹' percolates p := by
    intro u hu
    apply hu.mono
    intro z hz
    apply Reach.mono_occupied _ hz
    intro v hv
    apply decide_eq_true
    have h := of_decide_eq_true hv
    change u (x+v) ≤ p
    by_cases hmem : x+v ∈ f
    · have h1 : (1 : unitInterval) ≤ p := by simpa [exteriorRanks, hmem] using h
      exact (unitInterval.le_one _).trans h1
    · simpa [exteriorRanks, hmem] using h
  have hmap : marks.map shift = marks := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Site ↦ (volume : Measure unitInterval)) (f := fun v ↦ x+v)
    (fun _ _ h ↦ add_left_cancel h)
  calc
    _ ≤ marks.real (shift ⁻¹' percolates p) := measureReal_mono sub (measure_ne_top _ _)
    _ = theta p := by
      have mp : MeasurePreserving shift marks marks :=
        ⟨Measurable.of_eval fun v ↦ measurable_pi_apply _, hmap⟩
      exact mp.measureReal_preimage (percolates_measurable p).nullMeasurableSet

/-- Learning the cluster in the domain exposes its vertices and its inner boundary.
The exterior continuation is independent of these observations. -/
private theorem exposed_exit_mass (p : unitInterval) (f k : Finset Site) (x : Site) :
    marks.real (pattern p f k ∩ exteriorEvent p f x) ≤ marks.real (pattern p f k) * theta p := by
  let obs : Set (f → unitInterval) := univ.pi (fun z ↦ if z.val ∈ k then Iic p else Ioi p)
  have ho : MeasurableSet obs := MeasurableSet.univ_pi fun z ↦ by
    split <;> measurability
  have eq : (fun (u : Ranks) (z : (f : Set Site)) ↦ u z) ⁻¹' obs = pattern p f k := by
    ext u
    simp [obs, pattern, Set.mem_pi]
  have ind : iIndepFun (fun (i : Site) (u : Ranks) ↦ u i) marks :=
    iIndepFun_infinitePi (P := fun _ : Site ↦ (volume : Measure unitInterval))
      (X := fun _ v ↦ v) (fun _ ↦ measurable_id)
  have hi := iIndepFun.indepFun_set (f : Set Site) (f : Set Site)ᶜ disjoint_compl_right ind
    (fun i ↦ measurable_pi_apply i)
  have h := hi.measure_inter_preimage_eq_mul obs (exteriorRanks f x ⁻¹' percolates p) ho
    ((percolates_measurable p).preimage (exteriorRanks_measurable f x))
  rw [eq] at h
  change marks (pattern p f k ∩ exteriorEvent p f x) =
    marks (pattern p f k) * marks (exteriorEvent p f x) at h
  rw [measureReal_def, h, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (exterior_mass_le p f x) ENNReal.toReal_nonneg

/-- The infinite-cluster density satisfies the finite-domain exit inequality. -/
theorem theta_le_exitCost_mul (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    theta p ≤ exitCost d (p : ℝ) * theta p := by
  let event := fun (k : Finset Site) (x : Site) ↦
    pattern p (exposedSites d k) k ∩ exteriorEvent p (exposedSites d k) x
  have cover : percolates p ⊆ ⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x := by
    intro u hu
    obtain ⟨ho, x, hx, hinf⟩ := infinite_remainder hd hu
    simp only [mem_iUnion]
    exact ⟨insideCluster d (occupiedAt p u), actual_rootedAnimal hd ho, x, hx,
      actual_pattern d p u, residual_subset_exterior p _ x hinf⟩
  calc
    theta p ≤ marks.real (⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x) :=
      measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ rootedAnimals d, marks.real (⋃ x ∈ exits d k, event k x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k, marks.real (event k x) :=
      Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals d, ∑ _x ∈ exits d k, marks.real (pattern p (exposedSites d k) k) * theta p :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦ exposed_exit_mass p _ k x
    _ = exitCost d (p : ℝ) * theta p := by
      rw [exitCost, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [pattern_mass p (show k ⊆ exposedSites d k from Finset.subset_union_left)]
      simp [mul_assoc]

/-- A strict finite test proves a lower bound on the actual infinite-lattice threshold. -/
theorem finite_exit_criterion (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hcost : exitCost d (p : ℝ) < 1) : theta p = 0 ∧ p ≤ criticalProbability := by
  have hz : theta p = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra! hpos
    have hpos' : 0 < theta p := hpos
    exact (theta_le_exitCost_mul d hd p).not_gt (by simpa using mul_lt_mul_of_pos_right hcost hpos')
  refine ⟨hz, le_sInf (fun q hq ↦ ?_)⟩
  by_contra! hqp
  exact (show 0 < theta q from hq).not_ge (hz ▸ theta_mono hqp.le)

end SquareSite
