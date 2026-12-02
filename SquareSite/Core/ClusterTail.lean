module

public import SquareSite.Core.FiniteClusters

/-! The event that the origin cluster has at least n+1 vertices is decided in the ball
of radius n. The definition by finite witnesses also covers infinite clusters. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval

namespace SquareSite

theorem card_reached_of_not_stops {o : Site → Bool} {n : ℕ} (h : ¬ stops o n) :
    n + 1 ≤ (reached o n).card := by
  induction n with
  | zero =>
    by_cases ho : o (0, 0) = true
    · simp [reached, ho]
    · exact False.elim (h (by simp [stops, reached, ho]))
  | succ n ih =>
    have hn : ¬ stops o n := fun hs ↦ h (stops_succ hs)
    have hlt := Finset.card_lt_card ((reached_subset_succ o n).ssubset_of_ne (Ne.symm hn))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn) hlt)

/-- Once the search has stopped, it contains the entire cluster. Otherwise it has
already found at least one new vertex at every step. -/
theorem cluster_larger_iff {o : Site → Bool} (n : ℕ) :
    (∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, BReach o z) ↔ n < (reached o n).card := by
  constructor
  · rintro ⟨s, hs, hr⟩
    by_cases h : stops o n
    · exact lt_of_lt_of_le hs (Finset.card_le_card (fun z hz ↦ mem_reached_of_stops h (hr z hz)))
    · exact card_reached_of_not_stops h
  · intro h
    exact ⟨_, h, fun _ hz ↦ reach_iff_mem_reached.mpr ⟨n, hz⟩⟩

private theorem clusterSizeEvent_decomposition (p : unitInterval) (n : ℕ) :
    clusterSizeEvent p n = ⋃ a ∈ clusterSizeMasks n, pattern p (ball n) a := by
  ext u
  change (∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, BReach (occupiedAt p u) z) ↔ _
  rw [cluster_larger_iff]
  simp only [mem_iUnion]
  constructor
  · intro h
    let a := (ball n).filter fun z ↦ occupiedAt p u z = true
    have ha : u ∈ pattern p (ball n) a := pattern_mem.mpr fun z hz ↦ by simp [a, hz]
    rw [reached_congr (pattern_mem.mp ha)] at h
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), h⟩, ha⟩
  · rintro ⟨a, ha, hu⟩
    rw [reached_congr (pattern_mem.mp hu)]
    exact (Finset.mem_filter.mp ha).2

theorem clusterTail_eq_measure (n : ℕ) (p : unitInterval) :
    clusterTail n p = marks.real (clusterSizeEvent p n) := by
  rw [clusterSizeEvent_decomposition]
  exact (measure_pattern_family p _ _ (fun a ha ↦
    Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)).symm

theorem clusterSizeEvent_measurable (p : unitInterval) (n : ℕ) :
    MeasurableSet (clusterSizeEvent p n) := by
  rw [clusterSizeEvent_decomposition]
  exact (clusterSizeMasks n).measurableSet_biUnion (fun a _ ↦ pattern_measurable p _ a)

theorem clusterTail_mono (n : ℕ) : Monotone (clusterTail n) := by
  intro p q hpq
  rw [clusterTail_eq_measure, clusterTail_eq_measure]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro u h
  rw [clusterSizeEvent, Set.mem_ofPred_eq, cluster_larger_iff] at h ⊢
  exact lt_of_lt_of_le h (Finset.card_le_card (reached_mono_sites (fun z hz ↦
    decide_eq_true (show u z ≤ q from le_trans (of_decide_eq_true hz) hpq)) n))

theorem clusterSize_inter (p : unitInterval) : ⋂ n, clusterSizeEvent p n = percolates p := by
  ext u
  simp only [mem_iInter]
  constructor
  · intro h hf
    obtain ⟨s, hs, hr⟩ := h hf.toFinset.card
    exact hs.not_ge (Finset.card_le_card (fun z hz ↦ hf.mem_toFinset.mpr (hr z hz)))
  · intro h n
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (n + 1)
    exact ⟨s, by omega, fun _ hz ↦ hs hz⟩

theorem percolates_measurable (p : unitInterval) : MeasurableSet (percolates p) := by
  rw [← clusterSize_inter]
  exact MeasurableSet.iInter (clusterSizeEvent_measurable p)

theorem tendsto_clusterTail (p : unitInterval) :
    Tendsto (fun n ↦ clusterTail n p) atTop (𝓝 (theta p)) := by
  have ant : Antitone (clusterSizeEvent p) := by
    intro n m hnm u h
    obtain ⟨s, hs, hr⟩ := h
    exact ⟨s, lt_of_le_of_lt hnm hs, hr⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top marks _)).comp
    (tendsto_measure_iInter_atTop (μ := marks)
      (fun n ↦ (clusterSizeEvent_measurable p n).nullMeasurableSet) ant
      ⟨0, measure_ne_top _ _⟩)
  simpa only [clusterTail_eq_measure, clusterSize_inter, Function.comp_def, ← measureReal_def, theta_eq_percolates] using lim

theorem not_stopped_le_clusterTail (n : ℕ) (p : unitInterval) :
    1 - stoppedProbability n p ≤ clusterTail n p := by
  rw [stoppedProbability_eq_measure, clusterTail_eq_measure,
    ← probReal_compl_eq_one_sub (stoppedEvent_measurable p n)]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro u hu
  exact (cluster_larger_iff n).mpr (card_reached_of_not_stops hu)

theorem stoppedProbability_le_extinction (n : ℕ) (p : unitInterval) :
    stoppedProbability n p ≤ 1 - theta p := by
  apply ge_of_tendsto (tendsto_stoppedProbability p)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [stoppedProbability_eq_measure, stoppedProbability_eq_measure]
  exact measureReal_mono ((monotone_nat_of_le_succ
    (fun i ↦ show stoppedEvent p i ⊆ stoppedEvent p (i+1) from fun _ h ↦ stops_succ h)) hm)

end SquareSite
