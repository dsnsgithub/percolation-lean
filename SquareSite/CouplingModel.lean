module

public import SquareSite.LayerModel

/-! The shape of the infinite-lattice coupling produced by the exploration argument of
`square_site_percolation_bound.pdf` (docs branch), stated as a plain definition so that
Comparator targets can refer to it. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SquareSite.Comparison

/-- The root column `(0,0)` of the two-layer graph has both of its sites open at density `p`. -/
def rootColumnOpen (p : unitInterval) : Set LayerRanks :=
  {w | w ((0,0),0) ≤ p ∧ w ((0,0),1) ≤ p}

/-- A joint law of square-lattice marks (density `q`) and two-layer marks (density `p`).
Its first marginal is the independent law `marks`. Its second marginal is bounded by a
finite multiple of the independent law `layerMarks` (the exploration of the note produces
the conditional law given `rootColumnOpen p`, which is bounded by `p⁻²` times `layerMarks`).
Almost surely, percolation of the square-lattice origin at `q` forces percolation of the
lower root site in the two-layer graph at `p`. -/
def ComparisonCoupling (q p : unitInterval) : Prop :=
  ∃ ν : Measure (Ranks × LayerRanks), ∃ c : ℝ≥0∞, c ≠ ∞ ∧
    ν.map Prod.fst = marks ∧ ν.map Prod.snd ≤ c • layerMarks ∧
    ∀ᵐ x ∂ν, x.1 ∈ percolates q → x.2 ∈ graphPercolates layerAdjacent ((0,0),0) p

/-- The form in which the note's exploration delivers the coupling: the second marginal is
exactly the two-layer law conditioned on the root column being two-open. -/
def ConditionedCoupling (q p : unitInterval) : Prop :=
  ∃ ν : Measure (Ranks × LayerRanks),
    ν.map Prod.fst = marks ∧
    ν.map Prod.snd = (layerMarks (rootColumnOpen p))⁻¹ • layerMarks.restrict (rootColumnOpen p) ∧
    ∀ᵐ x ∂ν, x.1 ∈ percolates q → x.2 ∈ graphPercolates layerAdjacent ((0,0),0) p

end SquareSite.Comparison
