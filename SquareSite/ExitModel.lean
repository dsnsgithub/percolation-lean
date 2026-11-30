module

public import SquareSite.Model

/-! A finite test for extinction. Each connected open cluster in D fixes open sites
in the cluster and closed sites on its boundary inside D. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite

/-- Explore with all sites outside D closed. -/
def insideCluster (d : Finset Site) (o : Site → Bool) : Finset Site :=
  reached (fun z ↦ decide (z ∈ d) && o z) d.card

def rootedAnimals (d : Finset Site) : Finset (Finset Site) :=
  d.powerset.filter fun k ↦ (0, 0) ∈ k ∧ insideCluster k (fun _ ↦ true) = k

/-- Distinct sites outside D adjacent to the cluster K. -/
def exits (d k : Finset Site) : Finset Site := k.biUnion neighbors \ d

/-- Sites whose open or closed status is specified by an explored cluster. -/
def exposedSites (d k : Finset Site) : Finset Site := k ∪ (k.biUnion neighbors ∩ d)

/-- Expected number of distinct exterior neighbours of the open origin cluster in D.
This polynomial can be evaluated in rational arithmetic. -/
def exitCost {R : Type*} [CommRing R] (d : Finset Site) (p : R) : R :=
  ∑ k ∈ rootedAnimals d, (exits d k).card * (p ^ k.card * (1-p) ^ (exposedSites d k \ k).card)

/-- A rational finite test. Returning zero also covers out-of-range inputs. -/
def testedLowerBound (q : ℚ) (r : ℕ) : ℚ :=
  if 0 ≤ q ∧ q ≤ 1 ∧ exitCost (ball r) q < 1 then q else 0

/-- Enumerate pairs of a rational parameter and a natural radius. Retain the
largest certified lower bound seen in the first N tests. -/
def rationalLowerBound : ℕ → ℚ
  | 0 => 0
  | n+1 =>
    let next := match Encodable.decode (α := ℚ × ℕ) n with
      | some (q,r) => testedLowerBound q r
      | none => 0
    max (rationalLowerBound n) next

end SquareSite
