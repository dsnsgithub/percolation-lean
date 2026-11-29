module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Defs

/-! Finite rational tests from pages 3–5 of the attachment. A mask is the set of successful
slots. Majority slots are numbered from 0, and the optional minority slot comes last. -/

@[expose] public section

namespace SquareSite.Comparison.Local

structure Shape where
  majority : ℕ
  minority : Bool
  deriving DecidableEq

def shapes : Finset Shape := {⟨0,true⟩, ⟨1,false⟩, ⟨1,true⟩, ⟨2,false⟩, ⟨2,true⟩}

abbrev Mask := Finset ℕ

def Shape.masks (s : Shape) : Finset Mask := (Finset.range (s.majority + s.minority.toNat)).powerset

def Shape.upperEvents (s : Shape) : Finset (Finset Mask) :=
  s.masks.powerset.filter fun U ↦ U.Nonempty ∧ U ≠ s.masks ∧
    ∀ x ∈ U, ∀ y ∈ s.masks, x ⊆ y → y ∈ U

inductive Parent | weak | strong | both deriving DecidableEq

def natural (q : ℚ) : Parent → ℚ
  | .weak => 1 - q
  | _ => 1 - q^2

def discard : Parent → Option Bool → ℚ
  | .both, none => 4/39
  | .strong, some true => 5/36
  | .both, some true => 6/59
  | _, _ => 0

def successes (s : Shape) (y : Mask) : ℕ := ((Finset.range s.majority) ∩ y).card

def minorityBit (s : Shape) (y : Mask) : Option Bool :=
  if s.minority then some (decide (s.majority ∈ y)) else none

def retention (H : ℚ) (m j : ℕ) : ℚ := if m = 2 ∧ j = 1 then H else 1

def majorityFactor (q : ℚ) (m j : ℕ) (a : Parent) (r : Option Bool) : ℚ :=
  let u := natural q a
  if m < 2 then (1-u)^(m-j) else
    match j with
    | 0 => (1-u)^2
    | 1 => 1-u + discard a r * u
    | _ => 1 - 2 * discard a r

def recordFactor (q h : ℚ) (m j : ℕ) (b : Option Bool) (a : Parent) : ℚ :=
  let A := majorityFactor q m j a
  match b with
  | some false =>
    if a = .strong then q * A (some false)
    else q^2 * A (some false) + (1-h)*(1-q)*q * A (some true)
  | _ => A b

def inputFloor (m : ℕ) : ℚ := if m = 2 then 11/25 else 1/5

/-- Descendant, orientation-change and same-orientation inequalities, with T=N=1/5
and Z=11/25. The latter two only apply if a child of the indicated kind succeeded. -/
def ratioTests (q H : ℚ) (s : Shape) (y : Mask) : Prop :=
  let j := successes s y
  let b := minorityBit s y
  let h := retention H s.majority j
  let L := recordFactor q h s.majority j b
  let B := (1-q)*L .both + q*L .weak*(1/5)^j
  let w := if b = some true then 1 / (1+h*q) else 1
  (1-1/5)*B > (1/5)*q*L .strong ∧
    (b = some true → (h-1/5)*B > (1/5)*q*L .strong) ∧
    (0 < j → (1-11/25)*((1-q)*L .both + q*L .strong*inputFloor s.majority*w) > (11/25)*q*L .weak)

instance (q H : ℚ) (s : Shape) (y : Mask) : Decidable (ratioTests q H s y) := by
  unfold ratioTests
  infer_instance

/-- Probability of a particular recorded mask for the specified parent state. -/
def maskMass (q H : ℚ) (s : Shape) (y : Mask) (a : Parent) : ℚ :=
  let j := successes s y
  let b := minorityBit s y
  let h := retention H s.majority j
  let minorityMass := if b = some true then
    (if a = .strong then 1-q else (1-q)*(1+h*q)) else 1
  (natural q a)^j * recordFactor q h s.majority j b a * minorityMass

/-- The excess over the product law on a single increasing event, scaled by 1+qv. -/
def productMargin (q H v : ℚ) (s : Shape) (U : Finset Mask) : ℚ :=
  ∑ y ∈ U, (q * maskMass q H s y .weak + q*v * maskMass q H s y .strong +
    (1-q) * maskMass q H s y .both -
    (1+q*v)*q^y.card*(1-q)^(s.majority + s.minority.toNat - y.card))

def allTests (q H : ℚ) : Prop :=
  q < 1-q^2 ∧ ∀ s ∈ shapes,
    (∀ y ∈ s.masks, ratioTests q H s y) ∧
    ∀ U ∈ s.upperEvents, 0 < productMargin q H (inputFloor s.majority) s U ∧
      0 < productMargin q H 1 s U

instance (q H : ℚ) : Decidable (allTests q H) := by
  unfold allTests
  infer_instance

end SquareSite.Comparison.Local
