module

public import SquareSite.Exit.Criterion

public section

open MeasureTheory Set
open scoped BigOperators

namespace SquareSite

@[expose] def exitEvent (d : Finset Site) (p : unitInterval) (x : Site) : Set Ranks :=
  {u | x ∈ exits d (insideCluster d (occupiedAt p u))}

private theorem exitEvent_decomposition {d : Finset Site} (hd : (0,0) ∈ d)
    (p : unitInterval) (x : Site) :
    exitEvent d p x = ⋃ k ∈ (rootedAnimals d).filter (fun k ↦ x ∈ exits d k),
      pattern p (exposedSites d k) k := by
  ext u
  simp only [mem_iUnion, exitEvent, mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨v, hv, _⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
    have hr := ((insideCluster_iff _ _ _).mp hv).origin_open
    exact ⟨_, Finset.mem_filter.mpr ⟨actual_rootedAnimal hd (Bool.and_eq_true_iff.mp hr).2, hx⟩,
      actual_pattern d p u⟩
  · rintro ⟨k, hk, hu⟩
    rw [insideCluster_of_pattern (Finset.mem_filter.mp hk).1 hu]
    exact (Finset.mem_filter.mp hk).2

/-- The animal polynomial is exactly the sum of the probabilities of individual
exterior sites being adjacent to the origin cluster inside the domain. -/
theorem exitCost_eq_sum (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    exitCost d (p : ℝ) = ∑ x ∈ exits d d, marks.real (exitEvent d p x) := by
  have mass (x : Site) : marks.real (exitEvent d p x) =
      ∑ k ∈ rootedAnimals d, if x ∈ exits d k then
        (p : ℝ)^k.card * (1-p : ℝ)^(exposedSites d k \ k).card else 0 := by
    rw [exitEvent_decomposition hd, measureReal_biUnion_finset]
    · rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ pattern_mass _ Finset.subset_union_left
    · intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro u hua hub
      exact hab ((insideCluster_of_pattern (Finset.mem_filter.mp ha).1 hua).symm.trans
        (insideCluster_of_pattern (Finset.mem_filter.mp hb).1 hub))
    · exact fun k _ ↦ pattern_measurable p _ k
  simp_rw [mass]
  rw [Finset.sum_comm, exitCost]
  apply Finset.sum_congr rfl
  intro k hk
  have hsub := exits_mono d (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  simp

end SquareSite
