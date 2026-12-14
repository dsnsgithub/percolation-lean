module

public import SquareSite.MatchingDefs
public import SquareSite.Core.FiniteClusters

/-! Elementary comparisons between nearest-neighbour site percolation on `ℤ²` and site
percolation on its matching graph (`ℤ²` with diagonal adjacencies). -/

public section

open MeasureTheory Set

namespace SquareSite.Duality

open SquareSite.Comparison

theorem matchingAdjacent_of_mem_neighbors {u v : Site} (h : v ∈ neighbors u) :
    matchingAdjacent u v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  unfold matchingAdjacent
  simp only [ne_eq, Prod.mk.injEq]
  omega

/-- Every finite open nearest-neighbour path from the origin is also an open path in the
matching graph. -/
theorem reach_openPath {u : Ranks} {p : unitInterval} {z : Site}
    (h : BReach (occupiedAt p u) z) : openPath matchingAdjacent (fun v ↦ u v ≤ p) (0,0) z := by
  induction h with
  | origin h0 => exact ⟨by simpa [occupiedAt] using h0, .refl⟩
  | step _ edge hv ih =>
    exact ⟨ih.1, ih.2.tail ⟨matchingAdjacent_of_mem_neighbors edge, by simpa [occupiedAt] using hv⟩⟩

theorem percolates_subset_matching (p : unitInterval) :
    percolates p ⊆ graphPercolates matchingAdjacent (0,0) p := by
  intro u hu
  exact hu.mono fun z hz ↦ reach_openPath hz

/-- The matching graph has more edges, so its origin percolates at least as often. -/
theorem theta_le_matchingTheta (p : unitInterval) : theta p ≤ matchingTheta p := by
  rw [theta_eq_percolates]
  exact measureReal_mono (percolates_subset_matching p) (measure_ne_top _ _)

/-- Hence the matching critical probability is at most the square-lattice one. -/
theorem matchingCritical_le_criticalProbability : matchingCritical ≤ criticalProbability :=
  sInf_le_sInf fun _ hp ↦ (show 0 < theta _ from hp).trans_le (theta_le_matchingTheta _)

theorem graphPercolates_mono {V : Type*} (edge : V → V → Prop) (x : V) {p q : unitInterval}
    (hpq : p ≤ q) : graphPercolates edge x p ⊆ graphPercolates edge x q := by
  intro u hu
  refine hu.mono fun z hz ↦ ?_
  obtain ⟨h0, hpath⟩ := hz
  exact ⟨h0.trans hpq, Relation.ReflTransGen.mono (fun a b h ↦ ⟨h.1, h.2.trans hpq⟩) _ _ hpath⟩

theorem matchingTheta_mono : Monotone matchingTheta := fun _ _ hpq ↦
  measureReal_mono (graphPercolates_mono matchingAdjacent (0,0) hpq) (measure_ne_top _ _)

end SquareSite.Duality
