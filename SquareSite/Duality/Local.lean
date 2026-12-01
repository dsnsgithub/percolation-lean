module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

/-! Local (one unit cell) combinatorics for the mixed-edge pairing. Corners of a cell are
indexed `0,1,2,3` counter-clockwise; side `i` joins corners `i` and `i+1`. -/

@[expose] public section

namespace SquareSite.Duality

/-- Side `i` of a cell with corner colours `b` is mixed. -/
def mixedB (b : Fin 4 → Bool) (i : Fin 4) : Bool := b i != b (i+1)

/-- All four sides are mixed (checkerboard cell). -/
def checkerB (b : Fin 4 → Bool) : Bool :=
  mixedB b 0 && mixedB b 1 && mixedB b 2 && mixedB b 3

/-- Pairing of mixed sides inside a cell. In a checkerboard cell, sides are paired around
their common open corner. -/
def pairB (b : Fin 4 → Bool) (i j : Fin 4) : Bool :=
  (i != j) && mixedB b i && mixedB b j &&
    (!(checkerB b) || (j == i+1 && b j) || (i == j+1 && b i))

/-- The open endpoint of side `i` (meaningful for mixed sides). -/
def openEnd (b : Fin 4 → Bool) (i : Fin 4) : Fin 4 := if b i then i else i+1

/-- The closed endpoint of side `i` (meaningful for mixed sides). -/
def closedEnd (b : Fin 4 → Bool) (i : Fin 4) : Fin 4 := if b i then i+1 else i

theorem pairB_symm : ∀ (b : Fin 4 → Bool) (i j : Fin 4), pairB b i j = pairB b j i := by
  decide

theorem pairB_mixed : ∀ (b : Fin 4 → Bool) (i j : Fin 4), pairB b i j = true →
    mixedB b i = true ∧ mixedB b j = true := by
  decide

theorem pairB_ne : ∀ (b : Fin 4 → Bool) (i j : Fin 4), pairB b i j = true → i ≠ j := by
  decide

/-- Every mixed side has exactly one partner in the cell. -/
theorem pairB_exists : ∀ (b : Fin 4 → Bool) (i : Fin 4), mixedB b i = true →
    ∃ j, pairB b i j = true := by
  decide

theorem pairB_unique : ∀ (b : Fin 4 → Bool) (i j k : Fin 4), pairB b i j = true →
    pairB b i k = true → j = k := by
  decide

theorem openEnd_open : ∀ (b : Fin 4 → Bool) (i : Fin 4), mixedB b i = true →
    b (openEnd b i) = true := by
  decide

theorem closedEnd_closed : ∀ (b : Fin 4 → Bool) (i : Fin 4), mixedB b i = true →
    b (closedEnd b i) = false := by
  decide

/-- Paired sides have open endpoints linked by an open path inside the cell: either the
same corner, adjacent corners, or opposite corners with an open corner in between. -/
theorem pairB_openLink : ∀ (b : Fin 4 → Bool) (i j : Fin 4), pairB b i j = true →
    openEnd b i = openEnd b j ∨ openEnd b j = openEnd b i + 1 ∨ openEnd b i = openEnd b j + 1 ∨
      (openEnd b j = openEnd b i + 2 ∧
        (b (openEnd b i + 1) = true ∨ b (openEnd b i - 1) = true)) := by
  decide

end SquareSite.Duality
