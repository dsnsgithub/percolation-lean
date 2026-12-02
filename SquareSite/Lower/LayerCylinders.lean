module

public import SquareSite.Lower.Coupling

/-! Finite cylinder events for the two-layer graph, and the passage from finite-volume
couplings with a uniform constant to the infinite-lattice transfer. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SquareSite.Comparison

variable {V : Type*}

/-- Open paths of at most `n` steps. -/
def pathWithin (edge : V → V → Prop) (occ : V → Prop) (x : V) : ℕ → V → Prop
  | 0, z => occ x ∧ z = x
  | n + 1, z => pathWithin edge occ x n z ∨ ∃ y, pathWithin edge occ x n y ∧ edge y z ∧ occ z

theorem openPath_iff_within {edge : V → V → Prop} {occ : V → Prop} {x z : V} :
    openPath edge occ x z ↔ ∃ n, pathWithin edge occ x n z := by
  constructor
  · rintro ⟨hx, h⟩
    induction h with
    | refl => exact ⟨0, hx, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, hbc.1, hbc.2⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing z with
    | zero => obtain ⟨hx, rfl⟩ := hn; exact ⟨hx, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      rcases hn with hn | ⟨y, hy, he, hz⟩
      · exact ih hn
      · obtain ⟨hx, hp⟩ := ih hy
        exact ⟨hx, hp.tail ⟨he, hz⟩⟩

theorem pathWithin_measurable [Countable V] (edge : V → V → Prop) (x : V) (p : unitInterval)
    (n : ℕ) (z : V) :
    MeasurableSet {w : V → unitInterval | pathWithin edge (fun v ↦ w v ≤ p) x n z} := by
  induction n generalizing z with
  | zero =>
    simp only [pathWithin, ofPred_and]
    exact (measurableSet_le (measurable_pi_apply x) measurable_const).inter
      (MeasurableSet.const _)
  | succ n ih =>
    simp only [pathWithin, ofPred_or, ofPred_exists, ofPred_and]
    exact (ih z).union (MeasurableSet.iUnion fun y ↦ (ih y).inter
      ((MeasurableSet.const _).inter (measurableSet_le (measurable_pi_apply z) measurable_const)))

theorem openPath_measurable [Countable V] (edge : V → V → Prop) (x : V) (p : unitInterval)
    (z : V) : MeasurableSet {w : V → unitInterval | openPath edge (fun v ↦ w v ≤ p) x z} := by
  simp only [openPath_iff_within, ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦ pathWithin_measurable edge x p n z

theorem layerClusterEvent_measurable (p : unitInterval) (n : ℕ) :
    MeasurableSet (layerClusterEvent p n) := by
  have : layerClusterEvent p n = ⋃ s : Finset LayerSite,
      {_w : LayerRanks | n < s.card} ∩ ⋂ z ∈ s,
        {w : LayerRanks | openPath layerAdjacent (fun v ↦ w v ≤ p) ((0,0),0) z} := by
    ext w; simp [layerClusterEvent]
  rw [this]
  exact MeasurableSet.iUnion fun s ↦ (MeasurableSet.const _).inter
    (MeasurableSet.biInter s.countable_toSet fun z _ ↦ openPath_measurable _ _ _ z)

theorem layerClusterEvent_antitone (p : unitInterval) : Antitone (layerClusterEvent p) := by
  intro n m hnm w ⟨s, hs, hr⟩
  exact ⟨s, lt_of_le_of_lt hnm hs, hr⟩

theorem layerCluster_inter (p : unitInterval) :
    ⋂ n, layerClusterEvent p n = graphPercolates layerAdjacent ((0,0),0) p := by
  ext w
  simp only [mem_iInter]
  constructor
  · intro h hf
    obtain ⟨s, hs, hr⟩ := h hf.toFinset.card
    exact hs.not_ge (Finset.card_le_card (fun z hz ↦ hf.mem_toFinset.mpr (hr z hz)))
  · intro h n
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (n + 1)
    exact ⟨s, by omega, fun _ hz ↦ hs hz⟩

/-- Finite-volume couplings with a uniform constant give the transfer hypothesis. -/
theorem transfer_of_finite_couplings {q p : unitInterval} (h : FiniteComparisonCouplings q p) :
    0 < theta q → 0 < layerTheta p := by
  obtain ⟨c, hc, hn⟩ := h
  intro hθ
  have hpos : 0 < marks (percolates q) := by
    rw [theta_eq_percolates] at hθ
    exact (ENNReal.toReal_pos_iff.mp hθ).1
  have bound : ∀ n, marks (percolates q) ≤ c * layerMarks (layerClusterEvent p n) := by
    intro n
    obtain ⟨ν, h1, h2, hae⟩ := hn n
    have sub : percolates q ⊆ clusterSizeEvent q n := by
      rw [← clusterSize_inter]; exact iInter_subset _ n
    calc marks (percolates q) ≤ marks (clusterSizeEvent q n) := measure_mono sub
      _ = ν (Prod.fst ⁻¹' clusterSizeEvent q n) := by
        rw [← h1, Measure.map_apply measurable_fst (clusterSizeEvent_measurable q n)]
      _ ≤ ν (Prod.snd ⁻¹' layerClusterEvent p n) :=
        measure_mono_ae (by filter_upwards [hae] with x hx using hx)
      _ ≤ (ν.map Prod.snd) (layerClusterEvent p n) :=
        Measure.le_map_apply measurable_snd.aemeasurable _
      _ ≤ c * layerMarks (layerClusterEvent p n) := by simpa using h2 (layerClusterEvent p n)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := bound 0
    simp at this
    exact hpos.ne' this
  have lower : marks (percolates q) / c ≤ layerMarks (graphPercolates layerAdjacent ((0,0),0) p) := by
    rw [← layerCluster_inter, (layerClusterEvent_antitone p).measure_iInter
      (fun n ↦ (layerClusterEvent_measurable p n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n ↦ ?_
    rw [ENNReal.div_le_iff hc0 hc, mul_comm]
    exact bound n
  have : 0 < marks (percolates q) / c := ENNReal.div_pos hpos.ne' hc
  unfold layerTheta
  exact ENNReal.toReal_pos (this.trans_le lower).ne' (measure_ne_top _ _)

theorem finiteCouplings_of_conditioned {q p : unitInterval} (hp : 0 < (p : ℝ))
    (h : FiniteConditionedCouplings q p) : FiniteComparisonCouplings q p := by
  have hm : layerMarks (rootColumnOpen p) ≠ 0 := by
    rw [rootColumn_mass]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨(layerMarks (rootColumnOpen p))⁻¹, ENNReal.inv_ne_top.mpr hm, fun n ↦ ?_⟩
  obtain ⟨ν, h1, h2, hae⟩ := h n
  refine ⟨ν, h1, ?_, hae⟩
  rw [h2]
  intro s
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self s) _

/-- The lower bound from finite-volume conditioned couplings and the half-duality. -/
theorem lower_of_finite_conditioned (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hp : 0 < (p : ℝ))
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : FiniteConditionedCouplings q p) : q ≤ criticalProbability :=
  lower_of_layer_transfer_half q p hpq hdual
    (transfer_of_finite_couplings (finiteCouplings_of_conditioned hp h))

end SquareSite.Comparison
