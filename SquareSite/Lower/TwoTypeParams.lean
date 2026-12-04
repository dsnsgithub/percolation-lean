module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! ### Exact rational parameters and coupling kernels for the `0.5626720542016875` lower bound

Implements the two-type `(F, L)` retained-mark laws and explicit monotone coupling kernels
from Sections 1–4 of `checkerboard_and_layer_coupling.pdf` at
`q₀ = 5626720542016875 / 10000000000000000`, the 16-decimal truncation of the exact ceiling
`q* ≈ 0.5626720542016875` of the two-type scheme. All nonnegativity, normalization,
monotonicity, and marginal identities are verified in exact rational arithmetic via
`decide +kernel`. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Comparison.TwoType

/-- Certified rational lower bound `q₀ = 0.5626720542016875`, the 16-decimal truncation of
the exact two-type ceiling `q* ≈ 0.5626720542016875`. -/
def q₀Rat : ℚ := 5626720542016875 / 10000000000000000

/-- Dual two-layer density `p₀ = 1 - q₀ = 0.4373279457983125`. -/
def p₀Rat : ℚ := 1 - q₀Rat

/-- Type `F` (two majority slots allowed) weights `(w, s, c)`. -/
def wRat : ℚ := 420680485761232593 / 1000000000000000000
def sRat : ℚ := 13 / 50
def cRat : ℚ := 1 - wRat - sRat

/-- Type `L` (at most one majority slot allowed) weights `(v, t, d)`. -/
def vRat : ℚ := 452554325591036997 / 1000000000000000000
def tRat : ℚ := 6 / 25
def dRat : ℚ := 1 - vRat - tRat

/-- Nonempty retained marks relative to incoming step orientation:
`W` = weak (lower for `+`, upper for `-`), `S` = strong (upper for `+`, lower for `-`), `C` = both. -/
inductive Mark where
  | W | S | C
  deriving DecidableEq, Repr

/-- Retained or failure mark: `zero` denotes failure (no retained layer). -/
inductive Mark0 where
  | zero | W | S | C
  deriving DecidableEq, Repr

/-- Slot type of a queued successful column: `F` allows 2 majority slots, `L` allows at most 1. -/
inductive SlotType where
  | F | L
  deriving DecidableEq, Repr

instance : Fintype Mark where
  elems := {.W, .S, .C}
  complete x := by cases x <;> simp

instance : Fintype Mark0 where
  elems := {.zero, .W, .S, .C}
  complete x := by cases x <;> simp

instance : Fintype SlotType where
  elems := {.F, .L}
  complete x := by cases x <;> simp

def Mark.toMark0 : Mark → Mark0
  | .W => .W
  | .S => .S
  | .C => .C

def Mark0.toOption : Mark0 → Option Mark
  | .zero => none
  | .W => some .W
  | .S => some .S
  | .C => some .C

def Mark0.isSuccess : Mark0 → Bool
  | .zero => false
  | _ => true

/-- Inclusion order on `Mark0`: `zero ≤ W, S ≤ C`. -/
def Mark0.le (a b : Mark0) : Bool :=
  match a, b with
  | .zero, _ => true
  | _, .C => true
  | .W, .W => true
  | .S, .S => true
  | _, _ => false

/-- Type law `F = (w, s, c)` or `L = (v, t, d)` on nonempty marks `{W, S, C}`. -/
def typeLaw : SlotType → Mark → ℚ
  | .F, .W => wRat
  | .F, .S => sRat
  | .F, .C => cRat
  | .L, .W => vRat
  | .L, .S => tRat
  | .L, .C => dRat

/-- Single-site target law `ν_J = (p₀, q₀ J_W, q₀ J_S, q₀ J_C)`. -/
def targetLaw (typ : SlotType) : Mark0 → ℚ
  | .zero => p₀Rat
  | .W => q₀Rat * typeLaw typ .W
  | .S => q₀Rat * typeLaw typ .S
  | .C => q₀Rat * typeLaw typ .C

/-- Favorable reachable law `μ_+ = (q₀², p₀q₀, p₀q₀, p₀²)`. -/
def muPlus : Mark0 → ℚ
  | .zero => q₀Rat ^ 2
  | .W => p₀Rat * q₀Rat
  | .S => p₀Rat * q₀Rat
  | .C => p₀Rat ^ 2

/-- Unfavorable reachable law `μ_- = (q₀, p₀q₀, 0, p₀²)`. -/
def muMinus : Mark0 → ℚ
  | .zero => q₀Rat
  | .W => p₀Rat * q₀Rat
  | .S => 0
  | .C => p₀Rat ^ 2

/-- Mixture `μ_z = (1 - z) μ_- + z μ_+`. -/
def muMix (z : ℚ) (r : Mark0) : ℚ :=
  (1 - z) * muMinus r + z * muPlus r

/-- Closed-form monotone joint transport from `μ_z` to `ν_J`. -/
def singleJoint (z : ℚ) (typ : SlotType) (r out : Mark0) : ℚ :=
  let m0 := muMix z .zero
  let mW := muMix z .W
  let mS := muMix z .S
  let mC := muMix z .C
  let tW := targetLaw typ .W
  let tS := targetLaw typ .S
  let tC := targetLaw typ .C
  let defS := max 0 (tS - mS)
  let defW := max 0 (tW - mW)
  match r, out with
  | .zero, .zero => m0
  | .W, .W => min mW tW
  | .W, .zero => max 0 (mW - tW)
  | .S, .S => min mS tS
  | .S, .zero => max 0 (mS - tS)
  | .C, .C => tC
  | .C, .S => defS
  | .C, .W => defW
  | .C, .zero => mC - tC - defS - defW
  | _, _ => 0

/-- Conditional probability kernel `K(r → out)` for a single site. -/
def singleKernel (z : ℚ) (typ : SlotType) (r out : Mark0) : ℚ :=
  if muMix z r = 0 then
    if out = .zero then 1 else 0
  else
    singleJoint z typ r out / muMix z r

/-- The six concrete `(z, typ)` single-site coupling parameters used in the exploration. -/
def zMinF : ℚ := cRat / (1 - wRat)
def zMinL : ℚ := dRat / (1 - vRat)
def zMajF : ℚ := 1 - wRat
def zMajL : ℚ := 1 - vRat

/-- Input pair law `M = w μ_-^⊗2 + (1 - w) μ_+^⊗2` for two majority children of an `F` parent. -/
def pairInput (r₁ r₂ : Mark0) : ℚ :=
  wRat * muMinus r₁ * muMinus r₂ + (1 - wRat) * muPlus r₁ * muPlus r₂

/-- Target pair law `T(out₁, out₂)` (summed over the fair-coin order). -/
def pairTarget : Mark0 → Mark0 → ℚ
  | .zero, .zero => p₀Rat ^ 2
  | .zero, out₂ => p₀Rat * targetLaw .F out₂ / (1 : ℚ)
  | out₁, .zero => p₀Rat * targetLaw .F out₁ / (1 : ℚ)
  | out₁, out₂ =>
      match out₁.toOption, out₂.toOption with
      | some m₁, some m₂ =>
        (1 / 2) * q₀Rat ^ 2 *
          (typeLaw .F m₁ * typeLaw .L m₂ + typeLaw .L m₁ * typeLaw .F m₂)
      | _, _ => 0

/-- Conditional ordering probability given `(out₁, out₂)`:
when both succeed, `true` means child 1 gets `F` and child 2 gets `L`, `false` the reverse.
When at most one succeeds, `true` has probability 1. -/
def orderCond (out₁ out₂ : Mark0) (ord : Bool) : ℚ :=
  match out₁.toOption, out₂.toOption with
  | some m₁, some m₂ =>
    let a := typeLaw .F m₁ * typeLaw .L m₂
    let b := typeLaw .L m₁ * typeLaw .F m₂
    if ord then a / (a + b) else b / (a + b)
  | _, _ => if ord then 1 else 0

/-- Target joint law of `(out₁, out₂, ord)` for two majority children of an `F` parent. -/
def pairTargetOrd (out₁ out₂ : Mark0) (ord : Bool) : ℚ :=
  match out₁.toOption, out₂.toOption with
  | some m₁, some m₂ =>
    (1 / 2) * q₀Rat ^ 2 *
      (if ord then typeLaw .F m₁ * typeLaw .L m₂ else typeLaw .L m₁ * typeLaw .F m₂)
  | _, _ =>
    if ord then pairTarget out₁ out₂ else 0

/-- Explicit monotone joint transport from `pairInput` to `pairTarget`. -/
def pairJoint (r₁ r₂ out₁ out₂ : Mark0) : ℚ :=
  let Δ := fun a b ↦ pairInput a b - pairTarget a b
  let d00 := (pairTarget .zero .zero - pairInput .zero .zero) / 2
  let d0W := (pairTarget .zero .W - pairInput .zero .W) - Δ .W .W / 2
  let cToS := Δ .zero .C - d00 - d0W
  if r₁ = out₁ ∧ r₂ = out₂ then
    match r₁, r₂ with
    | .zero, .zero | .zero, .W | .W, .zero | .zero, .S | .S, .zero => pairInput r₁ r₂
    | _, _ => pairTarget r₁ r₂
  else
    match r₁, r₂, out₁, out₂ with
    | .W, .W, .zero, .W => Δ .W .W / 2
    | .W, .W, .W, .zero => Δ .W .W / 2
    | .zero, .C, .zero, .zero => d00
    | .C, .zero, .zero, .zero => d00
    | .zero, .C, .zero, .W => d0W
    | .C, .zero, .W, .zero => d0W
    | .zero, .C, .zero, .S => cToS
    | .C, .zero, .S, .zero => cToS
    | .W, .S, .zero, .S => Δ .W .S
    | .S, .W, .S, .zero => Δ .S .W
    | .W, .C, .zero, .S => Δ .W .C
    | .C, .W, .S, .zero => Δ .C .W
    | .S, .S, .zero, .S => Δ .S .S / 2
    | .S, .S, .S, .zero => Δ .S .S / 2
    | .S, .C, .zero, .S => Δ .S .C
    | .C, .S, .S, .zero => Δ .C .S
    | .C, .C, .zero, .S => Δ .C .C / 2
    | .C, .C, .S, .zero => Δ .C .C / 2
    | _, _, _, _ => 0

/-- Conditional probability kernel `K((r₁, r₂) → (out₁, out₂, ord))` for two majority children. -/
def pairKernel (r₁ r₂ out₁ out₂ : Mark0) (ord : Bool) : ℚ :=
  (pairJoint r₁ r₂ out₁ out₂ / pairInput r₁ r₂) * orderCond out₁ out₂ ord

/-! #### Kernel-verified exact rational properties -/

theorem typeLaw_nonneg : ∀ typ : SlotType, ∀ m : Mark, 0 ≤ typeLaw typ m := by
  decide +kernel

theorem typeLaw_sum : ∀ typ : SlotType, ∑ m : Mark, typeLaw typ m = 1 := by
  decide +kernel

theorem singleKernel_valid :
    ∀ p ∈ ([(1, SlotType.F), (zMajF, .F), (zMajL, .F),
            (1, .L), (zMinF, .L), (zMinL, .L)] : List (ℚ × SlotType)),
      (∀ r out : Mark0, 0 ≤ singleKernel p.1 p.2 r out) ∧
      (∀ r : Mark0, ∑ out : Mark0, singleKernel p.1 p.2 r out = 1) ∧
      (∀ r out : Mark0, singleKernel p.1 p.2 r out ≠ 0 → Mark0.le out r = true) ∧
      (∀ out : Mark0, ∑ r : Mark0, muMix p.1 r * singleKernel p.1 p.2 r out = targetLaw p.2 out) := by
  decide +kernel

theorem pairKernel_nonneg :
    ∀ r₁ r₂ out₁ out₂ : Mark0, ∀ ord : Bool, 0 ≤ pairKernel r₁ r₂ out₁ out₂ ord := by
  decide +kernel

theorem pairKernel_row_sum :
    ∀ r₁ r₂ : Mark0,
      ∑ out₁ : Mark0, ∑ out₂ : Mark0, ∑ ord : Bool, pairKernel r₁ r₂ out₁ out₂ ord = 1 := by
  decide +kernel

theorem pairKernel_monotone :
    ∀ r₁ r₂ out₁ out₂ : Mark0, ∀ ord : Bool,
      pairKernel r₁ r₂ out₁ out₂ ord ≠ 0 → Mark0.le out₁ r₁ = true ∧ Mark0.le out₂ r₂ = true := by
  decide +kernel

theorem pairKernel_marginal :
    ∀ out₁ out₂ : Mark0, ∀ ord : Bool,
      ∑ r₁ : Mark0, ∑ r₂ : Mark0, pairInput r₁ r₂ * pairKernel r₁ r₂ out₁ out₂ ord =
        pairTargetOrd out₁ out₂ ord := by
  decide +kernel

end SquareSite.Comparison.TwoType
