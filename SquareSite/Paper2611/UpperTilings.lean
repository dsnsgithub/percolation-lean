module

public import SquareSite.Paper2611.UpperModel
import Mathlib.Tactic.Linarith

/-! Combinatorics of Section 3.1 of 2611.01212v1 (upper bound). `J` adds both diagonals of every
unit square whose lower-left corner `(x,y)` has `x ≡ y (mod 2)`; `H` keeps only the diagonals of
odd–odd squares. Tiles are `z + 4k + {0,1,2,3}²` for `z = (0,0)` or `(1,1)`. We prove the
paper's claim that source and target graphs have identical cross-tile edges at both steps
(`J → H` on the first tiling, `H → S` on the second), and that the four independent factors
are exactly the intersections of a tile of one tiling with a tile of the other. -/

public section

namespace SquareSite.Paper2611

private theorem cross0 {c u v : Site} (h : diagonalOf c u v) (hc : tile 0 u ≠ tile 0 v) :
    c.1 % 4 = 3 ∨ c.2 % 4 = 3 := by
  rcases c with ⟨c1,c2⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [tile, Prod.ext_iff, ne_eq] at hc ⊢ <;> omega

private theorem cross1 {c u v : Site} (h : diagonalOf c u v) (hc : tile 1 u ≠ tile 1 v) :
    c.1 % 4 = 0 ∨ c.2 % 4 = 0 := by
  rcases c with ⟨c1,c2⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [tile, Prod.ext_iff, ne_eq] at hc ⊢ <;> omega

/-- First step: on the tiling based at `(0,0)`, `J` and `H` have the same cross-tile edges.
A crossing unit square has a lower-left coordinate `≡ 3 (mod 4)`, so it is never even–even. -/
theorem crossTile_J_H (u v : Site) (hc : tile 0 u ≠ tile 0 v) : adjJ u v ↔ adjH u v := by
  constructor
  · rintro (h | ⟨c, hp, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, by have := cross0 hd hc; omega, hd⟩
  · rintro (h | ⟨c, hp, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, by omega, hd⟩

/-- Second step: on the tiling based at `(1,1)`, `H` and `S` have the same cross-tile edges.
A crossing unit square has a lower-left coordinate `≡ 0 (mod 4)`, so it is never odd–odd. -/
theorem crossTile_H_S (u v : Site) (hc : tile 1 u ≠ tile 1 v) : adjH u v ↔ nearest u v := by
  constructor
  · rintro (h | ⟨c, hp, hd⟩)
    · exact h
    · exfalso; have := cross1 hd hc; omega
  · exact Or.inl

/-- `nearest` is the square-lattice adjacency of `SquareSite.neighbors`. -/
theorem nearest_iff (u v : Site) : nearest u v ↔ v ∈ neighbors u := by
  rcases u with ⟨a,b⟩; rcases v with ⟨c,d⟩
  simp [nearest, neighbors, Prod.ext_iff]
  omega

theorem factor_eq_iff (u v : Site) :
    factorKey u = factorKey v ↔ tile 0 u = tile 0 v ∧ tile 1 u = tile 1 v := by
  rcases u with ⟨a,b⟩; rcases v with ⟨c,d⟩
  simp only [factorKey, tile, Prod.ext_iff, decide_eq_decide]
  omega

end SquareSite.Paper2611
