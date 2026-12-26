import Statements
import SquareSite.Core.Model
import SquareSite.Core.ClusterTail

/-! Thresholding independent uniform marks gives the Boolean Bernoulli model
used in the statement. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace OpenProblems.QEDE038

private theorem open_of_bReach {ω : Config} {z : SquareSite.Site}
    (h : SquareSite.BReach ω z) : ω z = true := by
  cases h with
  | origin ho => exact ho
  | step _ _ hz => exact hz

private theorem percolates_iff_bReach (ω : Config) :
    Percolates ω ↔ (Set.ofPred (SquareSite.BReach ω)).Infinite := by
  have reach_of_path {z : SquareSite.Site} (ho : ω (0, 0) = true)
      (h : Relation.ReflTransGen (OpenStep ω) (0, 0) z) : SquareSite.BReach ω z := by
    induction h with
    | refl => exact .origin ho
    | tail _ hs ih => exact .step ih ((SquareSite.mem_neighbors_iff_adj _ _).mpr hs.1) hs.2.2
  by_cases ho : ω (0, 0) = true
  · have eq : {z | Relation.ReflTransGen (OpenStep ω) (0, 0) z} =
        Set.ofPred (SquareSite.BReach ω) := by
      ext z
      refine ⟨reach_of_path ho, ?_⟩
      intro h
      change SquareSite.BReach ω z at h
      induction h with
      | origin _ => exact .refl
      | step hu edge hv ih =>
        exact ih.tail ⟨(SquareSite.mem_neighbors_iff_adj _ _).mp edge, open_of_bReach hu, hv⟩
    unfold Percolates
    rw [eq]
  · have no_step : ∀ z, ¬ OpenStep ω (0, 0) z := fun _ h ↦ ho h.2.1
    have hf : {z | Relation.ReflTransGen (OpenStep ω) (0, 0) z} = {(0, 0)} := by
      ext z
      exact Relation.reflTransGen_iff_eq no_step
    have hb : Set.ofPred (SquareSite.BReach ω) = ∅ := by
      ext z
      simp [SquareSite.bReach_iff, SquareSite.Reach, ho]
    simp [Percolates, hf, hb]

private theorem percolates_measurable : MeasurableSet {ω : Config | Percolates ω} := by
  classical
  have eq : {ω : Config | Percolates ω} =
      ⋂ n : ℕ, {ω : Config | n < (SquareSite.reached ω n).card} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, percolates_iff_bReach,
      ← SquareSite.cluster_larger_iff]
    constructor
    · intro h n
      obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (n + 1)
      exact ⟨s, by omega, fun z hz ↦ hs hz⟩
    · intro h hf
      obtain ⟨s, hs, hr⟩ := h hf.toFinset.card
      exact hs.not_ge (Finset.card_le_card (fun z hz ↦ hf.mem_toFinset.mpr (hr z hz)))
  rw [eq]
  refine MeasurableSet.iInter fun n ↦ ?_
  let d := SquareSite.ball n
  let extend (a : d → Bool) : Config := fun z ↦ if hz : z ∈ d then a ⟨z, hz⟩ else false
  have restrict_meas : Measurable (fun (ω : Config) (z : d) ↦ ω z) :=
    measurable_pi_iff.mpr fun z ↦ measurable_pi_apply z.val
  have h : {ω : Config | n < (SquareSite.reached ω n).card} =
      (fun (ω : Config) (z : d) ↦ ω z) ⁻¹' {a | n < (SquareSite.reached (extend a) n).card} := by
    ext ω
    change n < (SquareSite.reached ω n).card ↔
      n < (SquareSite.reached (extend fun z ↦ ω z) n).card
    rw [SquareSite.reached_congr (o := ω) (o' := extend fun z ↦ ω z)
      (fun z hz ↦ by simp [extend, d, hz])]
  rw [h]
  exact MeasurableSet.of_discrete.preimage restrict_meas

private theorem threshold_preimage_true (p : unitInterval) :
    (fun u : unitInterval ↦ decide (u ≤ p)) ⁻¹' {true} = Set.Iic p := by
  ext u
  simp

private theorem measurable_threshold (p : unitInterval) :
    Measurable (fun u : unitInterval ↦ decide (u ≤ p)) := by
  apply measurable_to_bool
  rw [threshold_preimage_true]
  exact measurableSet_Iic

private theorem map_threshold (p : unitInterval) :
    (volume : Measure unitInterval).map (fun u ↦ decide (u ≤ p)) =
      bernoulliMeasure true false p := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_threshold p) (measurableSet_singleton b)]
  cases b with
  | false =>
    have preimage : (fun u : unitInterval ↦ decide (u ≤ p)) ⁻¹' {false} = Set.Ioi p := by
      ext u
      simp [not_le]
    rw [preimage, unitInterval.volume_Ioi]
    simpa using (ENNReal.coe_nnreal_eq (unitInterval.toNNReal (unitInterval.symm p))).symm
  | true =>
    rw [threshold_preimage_true, unitInterval.volume_Iic]
    simpa using (ENNReal.coe_nnreal_eq (unitInterval.toNNReal p)).symm

private theorem threshold_law (p : unitInterval) :
    SquareSite.marks.map (SquareSite.occupiedAt p) = perc p := by
  unfold SquareSite.marks SquareSite.occupiedAt perc
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_threshold p)]
  simp only [map_threshold]

private theorem theta_toReal (p : unitInterval) : (theta p).toReal = SquareSite.theta p := by
  have hm : Measurable (SquareSite.occupiedAt p) :=
    measurable_pi_iff.mpr fun z ↦ (measurable_threshold p).comp (measurable_pi_apply z)
  rw [theta, ← threshold_law, Measure.map_apply hm percolates_measurable,
    SquareSite.theta_eq_percolates, measureReal_def]
  have event : SquareSite.occupiedAt p ⁻¹' {ω | Percolates ω} = SquareSite.percolates p := by
    ext u
    exact percolates_iff_bReach (SquareSite.occupiedAt p u)
  rw [event]

private theorem theta_zero_iff (p : unitInterval) : theta p = 0 ↔ SquareSite.theta p = 0 := by
  have : IsProbabilityMeasure (perc p) := by unfold perc; infer_instance
  rw [← theta_toReal, ENNReal.toReal_eq_zero_iff]
  simp [theta, measure_ne_top]

private theorem theta_at_zero : theta 0 = 0 := by
  have hsubset : {ω : Config | Percolates ω} ⊆ (fun ω : Config ↦ ω (0, 0)) ⁻¹' {true} := by
    intro ω h
    by_contra ho
    have hb : Set.ofPred (SquareSite.BReach ω) = ∅ := by
      ext z
      simp [SquareSite.bReach_iff, SquareSite.Reach, show ω (0, 0) ≠ true from ho]
    exact (percolates_iff_bReach ω).mp h (by simp [hb])
  apply le_antisymm _ bot_le
  calc
    theta 0 ≤ perc 0 ((fun ω : Config ↦ ω (0, 0)) ⁻¹' {true}) := measure_mono hsubset
    _ = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply (0, 0)) (measurableSet_singleton true)]
      simp [perc, bernoulliMeasure_zero]

/-- The Bernoulli model and the uniform-mark coupling have the same critical probability. -/
theorem pc_eq_criticalProbability : pc = (SquareSite.criticalProbability : ℝ) := by
  let zeros : Set ℝ := {p | ∃ hp : p ∈ unitInterval, theta ⟨p, hp⟩ = 0}
  have zero_mem : (0 : ℝ) ∈ zeros := ⟨(0 : unitInterval).property, theta_at_zero⟩
  have upper : (1 : ℝ) ∈ upperBounds zeros := fun _ ⟨hp, _⟩ ↦ hp.2
  have bounded : BddAbove zeros := ⟨1, upper⟩
  have below_positive {p : unitInterval} (hp : 0 < SquareSite.theta p) :
      pc ≤ (p : ℝ) := by
    exact csSup_le ⟨0, zero_mem⟩ fun x hxz ↦ by
      obtain ⟨hx, hz⟩ := hxz
      by_contra! h
      have hle : p ≤ (⟨x, hx⟩ : unitInterval) := h.le
      have := hp.trans_le (SquareSite.theta_mono hle)
      rw [(theta_zero_iff _).mp hz] at this
      exact (lt_irrefl 0) this
  have nonneg : 0 ≤ pc := le_csSup bounded zero_mem
  have hpc : pc ∈ unitInterval := ⟨nonneg, csSup_le ⟨0, zero_mem⟩ upper⟩
  apply le_antisymm
  · exact (show (⟨pc, hpc⟩ : unitInterval) ≤ SquareSite.criticalProbability from
      le_sInf fun p hp ↦ below_positive hp)
  · by_contra! h
    obtain ⟨x, hpx, hxc⟩ := exists_between h
    have hx : x ∈ unitInterval :=
      ⟨nonneg.trans hpx.le, hxc.le.trans SquareSite.criticalProbability.property.2⟩
    have hzero : SquareSite.theta ⟨x, hx⟩ = 0 := by
      apply le_antisymm _ measureReal_nonneg
      by_contra! hpos
      exact hxc.not_ge (show (SquareSite.criticalProbability : ℝ) ≤ x from
        sInf_le (show (⟨x, hx⟩ : unitInterval) ∈ {p | 0 < SquareSite.theta p} from hpos))
    exact hpx.not_ge (le_csSup bounded ⟨hx, (theta_zero_iff _).mpr hzero⟩)

end OpenProblems.QEDE038
