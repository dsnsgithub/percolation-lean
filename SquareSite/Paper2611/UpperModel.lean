module

public import SquareSite.LayerModel

/-! Graph definitions for 2611.01212v1: the matching-lattice edges omitted by the column-graph
embedding (Section 2.3) and the graphs `J`, `H` and the two 4×4 tilings of Section 3.1. -/

@[expose] public section

namespace SquareSite.Paper2611

/-- A vertical matching-lattice edge `(a,b) — (a,b+1)` with `b - a` odd, in either orientation. -/
def omittedEdge (z w : Site) : Prop :=
  z.1 = w.1 ∧ ((w.2 = z.2 + 1 ∧ (z.2 - z.1) % 2 = 1) ∨ (z.2 = w.2 + 1 ∧ (w.2 - w.1) % 2 = 1))

/-- `u` and `v` are diagonal corners of the unit square whose lower-left corner is `c`. -/
def diagonalOf (c u v : Site) : Prop :=
  (u = c ∧ v = (c.1+1, c.2+1)) ∨ (v = c ∧ u = (c.1+1, c.2+1)) ∨
  (u = (c.1+1, c.2) ∧ v = (c.1, c.2+1)) ∨ (v = (c.1+1, c.2) ∧ u = (c.1, c.2+1))

def nearest (u v : Site) : Prop :=
  (u.1 = v.1 ∧ (v.2 = u.2+1 ∨ u.2 = v.2+1)) ∨ (u.2 = v.2 ∧ (v.1 = u.1+1 ∨ u.1 = v.1+1))

/-- The graph `J`: diagonals in squares with `x ≡ y (mod 2)`. -/
def adjJ (u v : Site) : Prop :=
  nearest u v ∨ ∃ c : Site, (c.1 - c.2) % 2 = 0 ∧ diagonalOf c u v

/-- The intermediate graph `H`: diagonals only in odd–odd squares. -/
def adjH (u v : Site) : Prop :=
  nearest u v ∨ ∃ c : Site, (c.1 % 2 = 1 ∧ c.2 % 2 = 1) ∧ diagonalOf c u v

/-- Tile index for the tiling based at `(z,z)`. -/
def tile (z : ℤ) (u : Site) : ℤ × ℤ := ((u.1 - z) / 4, (u.2 - z) / 4)

/-- The factor of a site: the `{1,2,3}²` block, the two three-site vectors and the corner,
translated by `4ℤ²`. Two sites share a factor iff they share a tile in both tilings. -/
def factorKey (u : Site) : (ℤ × Bool) × (ℤ × Bool) :=
  ((u.1 / 4, decide (u.1 % 4 = 0)), (u.2 / 4, decide (u.2 % 4 = 0)))

end SquareSite.Paper2611
