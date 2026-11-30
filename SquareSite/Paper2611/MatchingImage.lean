module

public import SquareSite.LayerModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The embedding of the two-layer column graph in the matching lattice from Section 2.3 of
2611.01212v1: `φ(x,y,j) = (x-y, x+y+j)` is `SquareSite.Comparison.layerCoordinates`.
Its image is the matching lattice with exactly the vertical edges `(a,b) — (a,b+1)` with
`b - a` odd removed, so it is a proper spanning subgraph. -/

@[expose] public section

namespace SquareSite.Paper2611

open SquareSite.Comparison

/-- A vertical matching-lattice edge `(a,b) — (a,b+1)` with `b - a` odd, in either orientation. -/
def omittedEdge (z w : Site) : Prop :=
  z.1 = w.1 ∧ ((w.2 = z.2 + 1 ∧ (z.2 - z.1) % 2 = 1) ∨ (z.2 = w.2 + 1 ∧ (w.2 - w.1) % 2 = 1))

theorem layer_image_iff (a b : LayerSite) :
    layerAdjacent a b ↔
      matchingAdjacent (layerCoordinates a) (layerCoordinates b) ∧
        ¬ omittedEdge (layerCoordinates a) (layerCoordinates b) := by
  rcases a with ⟨⟨x,y⟩, i⟩
  rcases b with ⟨⟨z,w⟩, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [layerAdjacent, forwardCross, neighbors, matchingAdjacent, layerCoordinates,
      omittedEdge, Prod.ext_iff] <;>
    omega

/-- The image of the column graph is a proper subgraph of the matching lattice. -/
theorem layer_image_proper : matchingAdjacent (0,1) (0,2) ∧
    ∀ a b : LayerSite, layerCoordinates a = (0,1) → layerCoordinates b = (0,2) →
      ¬ layerAdjacent a b := by
  refine ⟨by simp [matchingAdjacent], fun a b ha hb h ↦ ?_⟩
  have := ((layer_image_iff a b).1 h).2
  rw [ha, hb] at this
  exact this ⟨rfl, Or.inl ⟨rfl, by decide⟩⟩

end SquareSite.Paper2611
