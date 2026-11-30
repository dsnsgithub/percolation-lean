module

public import SquareSite.Model

/-! Definitions for the conditional Peierls upper bound: king-move (*-) paths of closed sites,
and the deterministic planar-duality input stated as a proposition. -/

@[expose] public section

namespace SquareSite

/-- King-move adjacency. -/
def starAdj (z w : Site) : Prop := max |w.1 - z.1| |w.2 - z.2| = 1

/-- A closed *-path with ℓ steps through ℓ+1 distinct sites, starting at (k,0). -/
def ClosedStarPath (o : Site → Bool) (ℓ : ℕ) (k : ℤ) : Prop :=
  ∃ c : Fin (ℓ + 1) → Site, Function.Injective c ∧ c 0 = (k, 0) ∧
    (∀ i : Fin ℓ, starAdj (c i.castSucc) (c i.succ)) ∧ ∀ i, o (c i) = false

/-- Deterministic planar input (standard; not proved here): if the origin is open and its open
cluster is finite, then a closed simple *-circuit surrounds the cluster. Cutting the circuit at a
point (k,0) of the positive horizontal axis gives a closed *-path with at least k steps. -/
def PlanarDuality : Prop :=
  ∀ o : Site → Bool, o (0, 0) = true → (Set.ofPred (Reach o)).Finite →
    ∃ ℓ k : ℕ, 1 ≤ k ∧ k ≤ ℓ ∧ ClosedStarPath o ℓ k

end SquareSite
