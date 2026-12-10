module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Site percolation on the square lattice ℤ²

This file is the whole model. Every site gets an independent uniform mark in [0,1]; a site is
open at level `p` when its mark is at most `p`, so the open sites are independent Bernoulli(p). -/

@[expose] public section

open MeasureTheory

namespace SquareSite

abbrev Site := ℤ × ℤ

/-- Nearest-neighbour adjacency: the sites differ by one step along exactly one axis. -/
def Adj (a b : Site) : Prop := |a.1 - b.1| + |a.2 - b.2| = 1

/-- Sites joined to the origin by a path of open sites, origin included.
Empty when the origin is closed. -/
def Reach (isOpen : Site → Prop) (z : Site) : Prop :=
  isOpen (0, 0) ∧ Relation.ReflTransGen (fun a b ↦ Adj a b ∧ isOpen b) (0, 0) z

/-- Independent uniform marks on all sites. -/
noncomputable def marks : Measure (Site → unitInterval) :=
  Measure.infinitePi fun _ : Site ↦ (volume : Measure unitInterval)

/-- Probability that the origin lies in an infinite open cluster at level `p`. -/
noncomputable def theta (p : unitInterval) : ℝ :=
  marks.real {u | Set.Infinite {z | Reach (fun w ↦ u w ≤ p) z}}

/-- The percolation threshold. The set is nonempty (`theta 1 = 1`), so the infimum in the
complete lattice [0,1] involves no junk value. -/
noncomputable def criticalProbability : unitInterval := sInf {p | 0 < theta p}

end SquareSite
