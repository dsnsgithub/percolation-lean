module

public import SquareSite.LocalTests

/-! The hidden local rule of the exploration (pages 2–3 of the note), written directly in
terms of child column states, natural two-layer connections, the discard rule `d(a,r)` and
the retention rule `h`. A column state is `(upper open, lower open)`. -/

@[expose] public section

namespace SquareSite.Comparison.Local

abbrev Column := Bool × Bool

def columns : List Column := [(false,false), (false,true), (true,false), (true,true)]

/-- Independent column law at site density `p = 1 - q`. -/
def columnMass (q : ℚ) (c : Column) : ℚ := (if c.1 then 1-q else q) * (if c.2 then 1-q else q)

/-- Natural connection in the two-layer graph between parent column `x` and a child column
`c` in a positive (`posdir = true`) or negative direction. Same-layer edges, plus the edge
from the upper site at `z` to the lower site at `z + eᵢ`. -/
def connects (posdir : Bool) (x c : Column) : Bool :=
  (x.1 && c.1) || (x.2 && c.2) || (if posdir then x.1 && c.2 else c.1 && x.2)

/-- Parent states W, S, C for a positive incoming orientation; layers swap for negative. -/
def parentColumn : Parent → Bool → Column
  | .weak, o => if o then (false,true) else (true,false)
  | .strong, o => if o then (true,false) else (false,true)
  | .both, _ => (true,true)

/-- The restricted minority child: lower-only for a positive parent, upper-only otherwise. -/
def restrictedChild (o : Bool) (c : Column) : Bool :=
  c == (if o then (false,true) else (true,false))

def childTuples : ℕ → List (List Column)
  | 0 => [[]]
  | n + 1 => (childTuples n).flatMap fun t ↦ columns.map (· :: t)

/-- Recorded majority masks with their probabilities, given the natural bits. -/
def majorityOutcomes (m : ℕ) (nat : ℕ → Bool) (d : ℚ) : List (Mask × ℚ) :=
  if m = 2 ∧ nat 0 = true ∧ nat 1 = true then [({0}, d), ({1}, d), ({0,1}, 1 - 2*d)]
  else [((Finset.range m).filter fun i ↦ nat i = true, 1)]

/-- Probability of the recorded mask `y` for a batch of shape `s` at a parent in state `a`
with incoming orientation `o`, by enumerating child columns and the fresh random draws. -/
def hiddenMass (q H : ℚ) (cfg : Settings) (s : Shape) (a : Parent) (o : Bool) (y : Mask) : ℚ :=
  let m := s.majority
  let x := parentColumn a o
  ((childTuples (m + s.minority.toNat)).map fun cs ↦
    let child := fun i ↦ cs.getD i (false,false)
    let nat := fun i ↦ connects o x (child i)
    let r : Option Bool := if s.minority then some (connects (!o) x (child m)) else none
    let w := (cs.map (columnMass q)).prod
    ((majorityOutcomes m nat (discard a r cfg)).map fun (M, wm) ↦
      let h := retention H m M.card
      let mins : List (Mask × ℚ) :=
        if r = some true then
          (if restrictedChild o (child m) then [({m}, h), (∅, 1-h)] else [({m}, 1)])
        else [(∅, 1)]
      (mins.map fun (Mi, wi) ↦ if M ∪ Mi = y then w * wm * wi else 0).sum).sum).sum

end SquareSite.Comparison.Local
