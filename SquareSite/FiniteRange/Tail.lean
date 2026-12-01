module

public import SquareSite.FiniteRange.Connections

/-! Discrete layer-cake bound for the size of the actual infinite-volume cluster.
It applies to every finite neighbourhood rule with summable connection probabilities. -/

@[expose] public section

open Set MeasureTheory Filter Classical
open scoped ENNReal Topology

namespace SquareSite.FiniteRange

def largeCluster (N : Neighbours) (p : unitInterval) (n : ℕ) : Set Ranks :=
  {u | ∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, Path N (occupiedAt p u) z}

theorem largeCluster_measurable (N : Neighbours) (p : unitInterval) (n : ℕ) :
    MeasurableSet (largeCluster N p n) := by
  have eq : largeCluster N p n =
      ⋃ s : Finset Site, ⋃ (_ : n < s.card), ⋂ z ∈ s, {u | Path N (occupiedAt p u) z} := by
    ext u
    simp [largeCluster]
  rw [eq]
  exact MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦
    s.measurableSet_biInter fun z _ ↦ path_event_measurable N p z

theorem scaled_largeCluster (N : Neighbours) (p : unitInterval) (hs : Summable (connectivity N p)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)*marks.real (largeCluster N p n)) atTop (𝓝 0) := by
  let A := largeCluster N p
  let B := fun z : Site ↦ {u : Ranks | Path N (occupiedAt p u) z}
  have ma := largeCluster_measurable N p
  have mb := path_event_measurable N p
  have dec : Antitone (fun n ↦ marks.real (A n)) := by
    intro i j hij
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro u ⟨s, h, hs⟩
    exact ⟨s,hij.trans_lt h,hs⟩
  apply scaled_tail_of_summable (fun _ ↦ measureReal_nonneg) dec (summable_of_sum_range_le
    (c := ∑' z, connectivity N p z) (fun _ ↦ measureReal_nonneg) ?_)
  intro n
  have point (u : Ranks) : ∑ j ∈ Finset.range n, (A j).indicator (1 : Ranks → ℝ≥0∞) u ≤
      ∑' z : Site, (B z).indicator (1 : Ranks → ℝ≥0∞) u := by
    let I := (Finset.range n).filter (fun j ↦ u ∈ A j)
    have ct : (∑ j ∈ Finset.range n, (A j).indicator (1 : Ranks → ℝ≥0∞) u) = (I.card : ℝ≥0∞) := by
      simp [I, indicator]
    rw [ct]
    by_cases hI : I.Nonempty
    · let j := I.max' hI
      have hj : j ∈ I := Finset.max'_mem _ _
      obtain ⟨s,hsz,hpath⟩ := (Finset.mem_filter.mp hj).2
      have sub : I ⊆ Finset.range (j+1) := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I i hi))
      have card : I.card ≤ s.card := by
        have le := Finset.card_le_card sub
        simp only [Finset.card_range] at le
        omega
      calc
        (I.card : ℝ≥0∞) ≤ s.card := by exact_mod_cast card
        _ = ∑ z ∈ s, (B z).indicator (1 : Ranks → ℝ≥0∞) u := by
          have he (z) (hz : z ∈ s) : (B z).indicator (1 : Ranks → ℝ≥0∞) u = 1 :=
            indicator_of_mem (show u ∈ B z from hpath z hz) _
          rw [Finset.sum_congr rfl he]
          simp
        _ ≤ _ := sum_le_tsum s
    · simp [Finset.not_nonempty_iff_eq_empty.mp hI]
  have h := lintegral_mono (μ := marks) point
  rw [lintegral_finsetSum _ (fun j _ ↦ measurable_one.indicator (ma j)),
    lintegral_tsum (fun z ↦ (measurable_one.indicator (mb z)).aemeasurable)] at h
  simp only [lintegral_indicator_one (ma _), lintegral_indicator_one (mb _)] at h
  have pos (z) : 0 ≤ connectivity N p z := measureReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg pos)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg),
    ENNReal.ofReal_tsum_of_nonneg pos hs]
  simpa only [connectivity, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

end SquareSite.FiniteRange
