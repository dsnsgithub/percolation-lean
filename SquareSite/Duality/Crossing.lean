module

public import SquareSite.LayerModel

/-! Crossing predicates for a finite board `[0,m] × [0,n]` of the square lattice.

* `openCrossingLR c m n`: an open nearest-neighbour path inside the board from column `0`
  to column `m`.
* `closedStarCrossingBT c m n`: a closed path in the matching graph (`*`-path, diagonal steps
  allowed) inside the board from row `0` to row `n`.

`c v = true` means that `v` is open. -/

@[expose] public section

namespace SquareSite.Duality

open SquareSite.Comparison

/-- The board `[0,m] × [0,n]`. -/
def inBoard (m n : ℕ) (v : Site) : Prop :=
  0 ≤ v.1 ∧ v.1 ≤ (m : ℤ) ∧ 0 ≤ v.2 ∧ v.2 ≤ (n : ℤ)

/-- One open nearest-neighbour step that stays inside the board. -/
def openStep (c : Site → Bool) (m n : ℕ) (u v : Site) : Prop :=
  v ∈ neighbors u ∧ inBoard m n v ∧ c v = true

/-- One closed matching-graph (`*`) step that stays inside the board. -/
def closedStarStep (c : Site → Bool) (m n : ℕ) (u v : Site) : Prop :=
  matchingAdjacent u v ∧ inBoard m n v ∧ c v = false

/-- Open nearest-neighbour left-right crossing of the board. -/
def openCrossingLR (c : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b : Site, inBoard m n a ∧ a.1 = 0 ∧ c a = true ∧ b.1 = (m : ℤ) ∧
    Relation.ReflTransGen (openStep c m n) a b

/-- Closed `*`-crossing of the board from the bottom row to the top row. -/
def closedStarCrossingBT (c : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b : Site, inBoard m n a ∧ a.2 = 0 ∧ c a = false ∧ b.2 = (n : ℤ) ∧
    Relation.ReflTransGen (closedStarStep c m n) a b

/-- Probability of an open nearest-neighbour left-right crossing of `[0,n]²` at density `p`. -/
noncomputable def crossProb (p : unitInterval) (n : ℕ) : ℝ :=
  marks.real {u | openCrossingLR (occupiedAt p u) n n}

/-- Open `*`-crossing at density `q`: a closed crossing for the complementary colouring. -/
noncomputable def starCrossProb (q : unitInterval) (n : ℕ) : ℝ :=
  marks.real {u | closedStarCrossingBT (fun z ↦ !decide (u z ≤ q)) n n}

end SquareSite.Duality
