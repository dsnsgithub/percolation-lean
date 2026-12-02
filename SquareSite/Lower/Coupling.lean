module

public import SquareSite.Lower.CouplingModel
public import SquareSite.Lower.Layers
public import SquareSite.Core.ClusterTail

/-! Reductions for the infinite-lattice coupling. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SquareSite.Comparison

instance : IsProbabilityMeasure layerMarks := by unfold layerMarks; infer_instance

private theorem neighbor_matching {a b : Site} (h : b ∈ neighbors a) : matchingAdjacent a b := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨z, w⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  simp only [matchingAdjacent, ne_eq, Prod.mk.injEq]
  omega

private theorem reach_openPath {p : unitInterval} {u : Ranks} {z : Site}
    (h : BReach (occupiedAt p u) z) : openPath matchingAdjacent (fun v ↦ u v ≤ p) (0,0) z := by
  induction h with
  | origin h0 => exact ⟨by simpa [occupiedAt] using h0, Relation.ReflTransGen.refl⟩
  | step _ edge hv ih =>
    exact ⟨ih.1, ih.2.tail ⟨neighbor_matching edge, by simpa [occupiedAt] using hv⟩⟩

/-- The square lattice is a subgraph of its matching lattice, with the same marks. -/
theorem theta_le_matchingTheta (p : unitInterval) : theta p ≤ matchingTheta p := by
  rw [theta_eq_percolates]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro u hu
  exact Set.Infinite.mono (fun z hz ↦ reach_openPath hz) hu

theorem matchingCritical_le_critical : matchingCritical ≤ criticalProbability := by
  apply le_sInf
  intro r hr
  exact sInf_le (s := {s | 0 < matchingTheta s})
    ((show 0 < theta r from hr).trans_le (theta_le_matchingTheta r))

/-- Only the inequality `1 ≤ p_c + p_c*` of the matching identity is used by the lower
bound, and it already gives Harris-type `1/2 ≤ p_c`. -/
theorem half_le_critical_of_dual
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ)) :
    (1/2 : ℝ) ≤ (criticalProbability : ℝ) := by
  have h : (matchingCritical : ℝ) ≤ (criticalProbability : ℝ) := matchingCritical_le_critical
  linarith

/-- The exploration reduction with only the needed half of the matching identity. -/
theorem lower_of_layer_transfer_half (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (htransfer : 0 < theta q → 0 < layerTheta p) : q ≤ criticalProbability := by
  by_cases hq : 0 < theta q
  · have hm : 0 < matchingTheta p := (htransfer hq).trans_le (layer_le_matching p)
    have hc : matchingCritical ≤ p := sInf_le (s := {s | 0 < matchingTheta s}) hm
    change (matchingCritical : ℝ) ≤ (p : ℝ) at hc
    change (q : ℝ) ≤ (criticalProbability : ℝ)
    linarith
  · apply le_sInf
    intro r hr
    by_contra! h
    exact hq ((show 0 < theta r from hr).trans_le (theta_mono h.le))

/-- A coupling of the shape produced by the exploration gives the transfer hypothesis. -/
theorem transfer_of_coupling {q p : unitInterval} (h : ComparisonCoupling q p) :
    0 < theta q → 0 < layerTheta p := by
  obtain ⟨ν, c, hc, h1, h2, hae⟩ := h
  intro hθ
  set A := graphPercolates layerAdjacent ((0,0),0) p
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have : ν univ = (ν.map Prod.fst) univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [this, h1]; exact measure_lt_top _ _
  have hpos : 0 < marks (percolates q) := by
    rw [theta_eq_percolates] at hθ
    exact (ENNReal.toReal_pos_iff.mp hθ).1
  have step1 : marks (percolates q) = ν (Prod.fst ⁻¹' percolates q) := by
    rw [← h1, Measure.map_apply measurable_fst (percolates_measurable q)]
  have step2 : ν (Prod.fst ⁻¹' percolates q) ≤ ν (Prod.snd ⁻¹' A) := by
    apply measure_mono_ae
    filter_upwards [hae] with x hx using hx
  have step3 : ν (Prod.snd ⁻¹' A) ≤ (ν.map Prod.snd) A :=
    Measure.le_map_apply measurable_snd.aemeasurable A
  have step4 : (ν.map Prod.snd) A ≤ c * layerMarks A := by
    have := h2 A
    simpa using this
  have hA : 0 < layerMarks A := by
    have : 0 < c * layerMarks A := hpos.trans_le (step1.le.trans (step2.trans (step3.trans step4)))
    exact (CanonicallyOrderedAdd.mul_pos.mp this).2
  unfold layerTheta
  exact ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)

/-- The lower bound produced by a comparison coupling, given the needed half of the
matching identity. -/
theorem lower_of_coupling (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : ComparisonCoupling q p) : q ≤ criticalProbability :=
  lower_of_layer_transfer_half q p hpq hdual (transfer_of_coupling h)

theorem rootColumnOpen_eq (p : unitInterval) :
    rootColumnOpen p = (({((0,0),0), ((0,0),1)} : Finset LayerSite) : Set LayerSite).pi
      (fun _ ↦ Iic p) := by
  ext w
  simp [rootColumnOpen]

theorem rootColumn_mass (p : unitInterval) :
    layerMarks (rootColumnOpen p) = ENNReal.ofReal ((p : ℝ)^2) := by
  rw [rootColumnOpen_eq, layerMarks, Measure.infinitePi_pi]
  · have hne : (((0,0),0) : LayerSite) ≠ ((0,0),1) := by decide
    rw [Finset.prod_pair hne]
    simp only [unitInterval.volume_Iic]
    rw [← ENNReal.ofReal_mul p.2.1, sq]
  · intro _ _; exact measurableSet_Iic

/-- The probability that the root column is two-open is `p²`. -/
theorem rootColumn_measureReal (p : unitInterval) :
    layerMarks.real (rootColumnOpen p) = (p : ℝ)^2 := by
  rw [measureReal_def, rootColumn_mass, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The conditioned coupling of the note is a comparison coupling with constant `p⁻²`. -/
theorem comparisonCoupling_of_conditioned {q p : unitInterval} (hp : 0 < (p : ℝ))
    (h : ConditionedCoupling q p) : ComparisonCoupling q p := by
  obtain ⟨ν, h1, h2, hae⟩ := h
  have hm : layerMarks (rootColumnOpen p) ≠ 0 := by
    rw [rootColumn_mass]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨ν, (layerMarks (rootColumnOpen p))⁻¹, ENNReal.inv_ne_top.mpr hm, h1, ?_, hae⟩
  rw [h2]
  intro s
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self s) _

/-- The lower bound from the coupling in the form the note constructs. -/
theorem lower_of_conditioned_coupling (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hp : 0 < (p : ℝ))
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : ConditionedCoupling q p) : q ≤ criticalProbability :=
  lower_of_coupling q p hpq hdual (comparisonCoupling_of_conditioned hp h)

end SquareSite.Comparison
