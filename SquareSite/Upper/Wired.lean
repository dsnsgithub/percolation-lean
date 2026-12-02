module

public import SquareSite.FiniteRange.Wired

/-! Specialization of the wired-boundary exploration to nearest neighbours. -/

@[expose] public section

namespace SquareSite

abbrev Escapes := FiniteRange.Escapes neighbors
noncomputable abbrev armIndicator := FiniteRange.armIndicator neighbors
noncomputable abbrev armProbability := FiniteRange.armProbability neighbors

theorem Escapes.mono {d a b : Finset Site} (hab : a ⊆ b) {z} (h : Escapes d a z) : Escapes d b z :=
  FiniteRange.Escapes.mono hab h

private theorem nearest_path {o : Site → Bool} {v} : FiniteRange.Path neighbors o v ↔ BReach o v := by
  constructor <;> intro h <;> induction h with
  | origin h => exact .origin h
  | step _ edge hv ih => exact .step ih edge hv

private theorem nearest_inside (d : Finset Site) (o : Site → Bool) :
    FiniteRange.inside neighbors d o = insideCluster d o := by
  ext v
  rw [FiniteRange.inside_iff, insideCluster_iff, nearest_path]

theorem nearest_potential (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    FiniteRange.potential neighbors d p = exitCost d (p : ℝ) := by
  unfold FiniteRange.potential
  simp only [nearest_inside]
  exact maskMean_exits d hd p

theorem arm_derivative_bound (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ exitCost s (p : ℝ)) :
    1-armProbability d p ≤ (1-(p : ℝ)) * deriv (armProbability d) p := by
  exact FiniteRange.arm_derivative_bound neighbors d hd p (fun s hs ↦
    (nearest_potential s hs p).symm ▸ hall s hs)

end SquareSite
