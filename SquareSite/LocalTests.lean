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

/-- The two discard probabilities used when the preliminary minority bit succeeds,
and the input floor for a vertex with two majority slots. The defaults reproduce
the constants in the attachment. -/
structure Settings where
  strongDiscard : ℚ := 5/36
  bothDiscard : ℚ := 6/59
  sameFloor : ℚ := 11/25
  deriving DecidableEq

def discard (a : Parent) (r : Option Bool) (cfg : Settings := {}) : ℚ :=
  match a, r with
  | .both, none => 4/39
  | .strong, some true => cfg.strongDiscard
  | .both, some true => cfg.bothDiscard
  | _, _ => 0

def successes (s : Shape) (y : Mask) : ℕ := ((Finset.range s.majority) ∩ y).card

def minorityBit (s : Shape) (y : Mask) : Option Bool :=
  if s.minority then some (decide (s.majority ∈ y)) else none

def retention (H : ℚ) (m j : ℕ) : ℚ := if m = 2 ∧ j = 1 then H else 1

def majorityFactor (q : ℚ) (m j : ℕ) (a : Parent) (r : Option Bool) (cfg : Settings := {}) : ℚ :=
  let u := natural q a
  if m < 2 then (1-u)^(m-j) else
    match j with
    | 0 => (1-u)^2
    | 1 => 1-u + discard a r cfg * u
    | _ => 1 - 2 * discard a r cfg

def recordFactor (q h : ℚ) (m j : ℕ) (b : Option Bool) (a : Parent) (cfg : Settings := {}) : ℚ :=
  let A := fun r ↦ majorityFactor q m j a r cfg
  match b with
  | some false =>
    if a = .strong then q * A (some false)
    else q^2 * A (some false) + (1-h)*(1-q)*q * A (some true)
  | _ => A b

def inputFloor (m : ℕ) (cfg : Settings := {}) : ℚ :=
  if m = 2 then cfg.sameFloor else min (1/5) cfg.sameFloor

/-- Descendant, orientation-change and same-orientation inequalities, with T=N=1/5
and Z supplied by the settings. The latter two only apply if a child of the indicated kind succeeded. -/
def ratioTests (q H : ℚ) (s : Shape) (y : Mask) (cfg : Settings := {}) : Prop :=
  let j := successes s y
  let b := minorityBit s y
  let h := retention H s.majority j
  let L := fun a ↦ recordFactor q h s.majority j b a cfg
  let B := (1-q)*L .both + q*L .weak*(1/5)^j
  let w := if b = some true then 1 / (1+h*q) else 1
  (1-1/5)*B > (1/5)*q*L .strong ∧
    (b = some true → (h-1/5)*B > (1/5)*q*L .strong) ∧
    (0 < j → (1-cfg.sameFloor)*((1-q)*L .both + q*L .strong*inputFloor s.majority cfg*w) > cfg.sameFloor*q*L .weak)

instance (q H : ℚ) (s : Shape) (y : Mask) (cfg : Settings) : Decidable (ratioTests q H s y cfg) := by
  unfold ratioTests
  infer_instance

/-- Probability of a particular recorded mask for the specified parent state. -/
def maskMass (q H : ℚ) (s : Shape) (y : Mask) (a : Parent) (cfg : Settings := {}) : ℚ :=
  let j := successes s y
  let b := minorityBit s y
  let h := retention H s.majority j
  let minorityMass := if b = some true then
    (if a = .strong then 1-q else (1-q)*(1+h*q)) else 1
  (natural q a)^j * recordFactor q h s.majority j b a cfg * minorityMass

/-- The excess over the product law on a single increasing event, scaled by 1+qv. -/
def productMargin (q H v : ℚ) (s : Shape) (U : Finset Mask) (cfg : Settings := {}) : ℚ :=
  ∑ y ∈ U, (q * maskMass q H s y .weak cfg + q*v * maskMass q H s y .strong cfg +
    (1-q) * maskMass q H s y .both cfg -
    (1+q*v)*q^y.card*(1-q)^(s.majority + s.minority.toNat - y.card))

def allTests (q H : ℚ) (cfg : Settings := {}) : Prop :=
  q < 1-q^2 ∧ ∀ s ∈ shapes,
    (∀ y ∈ s.masks, ratioTests q H s y cfg) ∧
    ∀ U ∈ s.upperEvents, 0 < productMargin q H (inputFloor s.majority cfg) s U cfg ∧
      0 < productMargin q H 1 s U cfg

instance (q H : ℚ) (cfg : Settings) : Decidable (allTests q H cfg) := by
  unfold allTests
  infer_instance

/-- An exact witness obtained by tuning the nonzero discard probabilities and floor Z. -/
def tunedSettings : Settings :=
  ⟨13887535/100000000, 10176011/100000000, 44000399/100000000⟩

/-- Every probability used for keeping or discarding a success is admissible. -/
def admissible (q h : ℚ) (cfg : Settings) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ h ∧ h ≤ 1 ∧ 1/5 ≤ cfg.sameFloor ∧ cfg.sameFloor ≤ 1 ∧
    1/5 ≤ 1/(1+q) ∧ ∀ a ∈ ({.weak, .strong, .both} : Finset Parent),
      ∀ r ∈ ({none, some false, some true} : Finset (Option Bool)),
        0 ≤ discard a r cfg ∧ 2*discard a r cfg ≤ 1

instance (q h : ℚ) (cfg : Settings) : Decidable (admissible q h cfg) := by
  unfold admissible
  infer_instance

/-- The mask masses sum to one separately for each shape and hidden parent state. -/
def normalized (q h : ℚ) (cfg : Settings) : Prop :=
  ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent),
    (∑ y ∈ s.masks, maskMass q h s y a cfg) = 1 ∧
    ∀ y ∈ s.masks, 0 ≤ maskMass q h s y a cfg

instance (q h : ℚ) (cfg : Settings) : Decidable (normalized q h cfg) := by
  unfold normalized
  infer_instance

end SquareSite.Comparison.Local
