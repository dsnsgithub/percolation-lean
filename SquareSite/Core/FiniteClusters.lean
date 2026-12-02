module

public import SquareSite.Core.Base
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval

namespace SquareSite

variable {o o' : Site → Bool} {z : Site} {m n : ℕ}

theorem reached_subset_succ (o : Site → Bool) (n : ℕ) :
    reached o n ⊆ reached o (n + 1) := Finset.subset_union_left

theorem reached_mono_time (o : Site → Bool) : Monotone (reached o) :=
  monotone_nat_of_le_succ (reached_subset_succ o)

private theorem mem_reached_succ :
    z ∈ reached o (n + 1) ↔
      z ∈ reached o n ∨ (∃ u ∈ reached o n, z ∈ neighbors u) ∧ o z = true := by
  simp [reached]

theorem reached_mono_sites (h : ∀ u, o u = true → o' u = true) (n : ℕ) :
    reached o n ⊆ reached o' n := by
  induction n with
  | zero =>
    intro z hz
    by_cases ho : o (0, 0) = true
    · simpa [reached, ho, h _ ho] using hz
    · simp [reached, ho] at hz
  | succ n ih =>
    intro z hz
    rw [mem_reached_succ] at hz ⊢
    rcases hz with hz | ⟨⟨u, hu, he⟩, ho⟩
    · exact Or.inl (ih hz)
    · exact Or.inr ⟨⟨u, ih hu, he⟩, h z ho⟩

private theorem reached_subset_ball (o : Site → Bool) (n : ℕ) : reached o n ⊆ ball n :=
  reached_mono_sites (fun _ _ ↦ rfl) n

theorem reached_congr (h : ∀ u ∈ ball n, o u = o' u) : reached o n = reached o' n := by
  induction n with
  | zero => simp [reached, h (0, 0) (by simp [ball, reached])]
  | succ n ih =>
    have prev := ih (fun u hu ↦ h u (reached_subset_succ _ n hu))
    ext z
    simp only [mem_reached_succ, prev]
    by_cases he : ∃ u ∈ reached o' n, z ∈ neighbors u
    · have hz : z ∈ ball (n + 1) := by
        obtain ⟨u, hu, edge⟩ := he
        exact mem_reached_succ.mpr (Or.inr ⟨⟨u, reached_subset_ball o' n hu, edge⟩, rfl⟩)
      rw [h z hz]
    · simp [he]

theorem reach_iff_mem_reached : BReach o z ↔ ∃ n, z ∈ reached o n := by
  constructor
  · intro hz
    induction hz with
    | origin h => exact ⟨0, by simp [reached, h]⟩
    | step _ edge h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, mem_reached_succ.mpr (Or.inr ⟨⟨_, hn, edge⟩, h⟩)⟩
  · rintro ⟨n, hn⟩
    induction n generalizing z with
    | zero =>
      by_cases h : o (0, 0) = true
      · simp [reached, h] at hn
        exact hn ▸ BReach.origin h
      · simp [reached, h] at hn
    | succ n ih =>
      rcases mem_reached_succ.mp hn with hn | ⟨⟨u, hu, edge⟩, h⟩
      · exact ih hn
      · exact BReach.step (ih hu) edge h

theorem stops_succ (h : stops o n) : stops o (n + 1) := by
  change reached o (n + 2) = reached o (n + 1)
  unfold reached
  rw [show reached o (n + 1) = reached o n from h]

/-- After a search has stopped, its frontier stays empty at every later step. -/
theorem reached_eq_of_stops (hn : stops o n) (k : ℕ) : reached o (n + k) = reached o n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change reached o (n + k + 1) = reached o n
    calc
      _ = reached o (n + 1) := by simp only [reached, ih]
      _ = _ := hn

theorem mem_reached_of_stops (hn : stops o n) (hz : BReach o z) : z ∈ reached o n := by
  obtain ⟨m, hm⟩ := reach_iff_mem_reached.mp hz
  exact reached_eq_of_stops hn m ▸ (reached_mono_time o (Nat.le_add_left m n) hm)

/-- The search stops in finite time exactly when the actual origin cluster is finite. -/
theorem finite_iff_stops : (Set.ofPred (BReach o)).Finite ↔ ∃ n, stops o n := by
  classical
  constructor
  · intro hc
    let s := hc.toFinset
    have witness (z : s) : ∃ n, z.val ∈ reached o n :=
      reach_iff_mem_reached.mp (hc.mem_toFinset.mp z.property)
    let N := s.attach.sup (fun z ↦ (witness z).choose)
    refine ⟨N, Finset.Subset.antisymm ?_ (reached_subset_succ o N)⟩
    intro z hz
    have hs : z ∈ s := hc.mem_toFinset.mpr (reach_iff_mem_reached.mpr ⟨_, hz⟩)
    let v : s := ⟨z, hs⟩
    exact reached_mono_time o (Finset.le_sup (f := fun z ↦ (witness z).choose)
      (s.mem_attach v)) (witness v).choose_spec
  · rintro ⟨n, hn⟩
    exact (reached o n).finite_toSet.subset (fun _ hz ↦ mem_reached_of_stops hn hz)

/-- A cylinder specifies exactly which sites of s are open. -/
def pattern (p : unitInterval) (s a : Finset Site) : Set Ranks :=
  (s : Set Site).pi fun z ↦ if z ∈ a then Iic p else Ioi p

theorem pattern_mem {p : unitInterval} {s a : Finset Site} {u : Ranks} :
    u ∈ pattern p s a ↔ ∀ z ∈ s, occupiedAt p u z = decide (z ∈ a) := by
  simp only [pattern, Set.mem_pi, Finset.mem_coe]
  apply forall₂_congr
  intro z _
  by_cases h : z ∈ a <;> simp [h, occupiedAt]

theorem pattern_measurable (p : unitInterval) (s a : Finset Site) :
    MeasurableSet (pattern p s a) := by
  apply MeasurableSet.pi s.countable_toSet
  intro z _
  split <;> measurability

theorem pattern_mass (p : unitInterval) {s a : Finset Site} (ha : a ⊆ s) :
    marks.real (pattern p s a) = (p : ℝ) ^ a.card * (1 - p : ℝ) ^ (s \ a).card := by
  rw [measureReal_def, marks, pattern, Measure.infinitePi_pi]
  · simp only [apply_ite volume, unitInterval.volume_Iic, unitInterval.volume_Ioi]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ha,
      ← Finset.sdiff_eq_filter]
    simp [ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
  · intro z _
    split <;> measurability

/-- Enumerating disjoint masks gives the probability of any finite family of patterns. -/
theorem measure_pattern_family (p : unitInterval) (s : Finset Site) (family : Finset (Finset Site))
    (hs : ∀ a ∈ family, a ⊆ s) :
    marks.real (⋃ a ∈ family, pattern p s a) =
      ∑ a ∈ family, (p : ℝ) ^ a.card * (1 - p : ℝ) ^ (s \ a).card := by
  rw [measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun a ha ↦ pattern_mass p (hs a ha)
  · intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro u hua hub
    apply hab
    ext z
    by_cases hz : z ∈ s
    · simpa using (pattern_mem.mp hua z hz).symm.trans (pattern_mem.mp hub z hz)
    · exact iff_of_false (fun h ↦ hz (hs a ha h)) (fun h ↦ hz (hs b hb h))
  · exact fun a _ ↦ pattern_measurable p _ a

def stoppedEvent (p : unitInterval) (n : ℕ) : Set Ranks :=
  {u | stops (occupiedAt p u) n}

private theorem stoppedEvent_decomposition (p : unitInterval) (n : ℕ) :
    stoppedEvent p n = ⋃ a ∈ stoppedMasks n, pattern p (ball (n + 1)) a := by
  ext u
  have local_test {a : Finset Site} (h : u ∈ pattern p (ball (n + 1)) a) :
      stops (occupiedAt p u) n ↔ stops (fun z ↦ decide (z ∈ a)) n := by
    have hh := pattern_mem.mp h
    unfold stops
    rw [reached_congr hh, reached_congr (fun z hz ↦ hh z (reached_subset_succ _ n hz))]
  simp only [Set.mem_iUnion, stoppedEvent, Set.mem_ofPred_eq]
  constructor
  · intro hs
    let a := (ball (n + 1)).filter fun z ↦ occupiedAt p u z = true
    have ha : u ∈ pattern p (ball (n + 1)) a := by
      apply pattern_mem.mpr
      intro z hz
      simp [a, hz]
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),
      (local_test ha).mp hs⟩, ha⟩
  · rintro ⟨a, ha, hu⟩
    exact (local_test hu).mpr (Finset.mem_filter.mp ha).2

theorem stoppedEvent_measurable (p : unitInterval) (n : ℕ) :
    MeasurableSet (stoppedEvent p n) := by
  rw [stoppedEvent_decomposition]
  exact (stoppedMasks n).measurableSet_biUnion
    fun a _ ↦ pattern_measurable p _ a

/-- The exact finite probability that the search has stopped by step n. -/
def stoppedProbability (n : ℕ) (p : unitInterval) : ℝ :=
  ∑ a ∈ stoppedMasks n, (p : ℝ) ^ a.card * (1 - p : ℝ) ^ ((ball (n + 1)) \ a).card

theorem stoppedProbability_eq_measure (n : ℕ) (p : unitInterval) :
    stoppedProbability n p = marks.real (stoppedEvent p n) := by
  rw [stoppedEvent_decomposition]
  exact (measure_pattern_family p _ _ (fun a ha ↦
    Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)).symm

theorem stoppedProbability_mem (n : ℕ) (p : unitInterval) :
    stoppedProbability n p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [stoppedProbability_eq_measure]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem stoppedProbability_continuous (n : ℕ) : Continuous (stoppedProbability n) := by
  unfold stoppedProbability
  fun_prop

theorem tendsto_stoppedProbability (p : unitInterval) :
    Tendsto (fun n ↦ stoppedProbability n p) atTop (𝓝 (1 - theta p)) := by
  have he : ⋃ n, stoppedEvent p n = (percolates p)ᶜ := by
    ext u
    rw [Set.mem_iUnion]
    change (∃ n, stops (occupiedAt p u) n) ↔ ¬ ¬ (Set.ofPred (BReach (occupiedAt p u))).Finite
    rw [not_not, finite_iff_stops]
  have hm : MeasurableSet ((percolates p)ᶜ) :=
    he ▸ MeasurableSet.iUnion (stoppedEvent_measurable p)
  have hm' : MeasurableSet (percolates p) := by simpa only [compl_compl] using hm.compl
  have inc : Monotone (stoppedEvent p) :=
    monotone_nat_of_le_succ fun _ _ h ↦ stops_succ h
  have lim := (ENNReal.tendsto_toReal (measure_ne_top marks _)).comp
    (tendsto_measure_iUnion_atTop (μ := marks) inc)
  simpa only [stoppedProbability_eq_measure, he, Function.comp_def, ← measureReal_def,
    probReal_compl_eq_one_sub hm', theta_eq_percolates] using lim

theorem theta_mono : Monotone theta := by
  intro p q hpq
  rw [theta_eq_percolates, theta_eq_percolates]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro u hu
  apply hu.mono
  intro z hz
  obtain ⟨n, hn⟩ := reach_iff_mem_reached.mp hz
  exact reach_iff_mem_reached.mpr ⟨n, reached_mono_sites
    (fun x h ↦ by simpa [occupiedAt] using (le_trans (of_decide_eq_true h) hpq : u x ≤ q)) n hn⟩

end SquareSite
