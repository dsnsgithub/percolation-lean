module

public import SquareSite.Model
public import SquareSite.LayerModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Definitions for the exact-value exploration track.

`allNat`/`allInt` are tiny structurally recursive Boolean loops that the kernel can run
under `decide +kernel` (no `native_decide`). `quadOK c₁ c₂` is an integer interval-arithmetic
test certifying that no polynomial `c₀ + c₁ x + c₂ x²` (any integer `c₀`) has a root in the
numerical envelope `[0.592746050782, 0.592746050794]` of published estimates of `p_c`. -/

@[expose] public section

namespace SquareSite.ExactValue

/-- `allNat n f` is `true` iff `f k = true` for every `k < n`. -/
def allNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allNat n f

/-- `allInt H f` checks `f c` for every integer `c` with `|c| ≤ H`. -/
def allInt (H : ℕ) (f : ℤ → Bool) : Bool :=
  allNat (2 * H + 1) (fun k ↦ f ((k : ℤ) - H))

/-- Scale of the envelope endpoints. -/
def scale : ℤ := 10 ^ 12
/-- Lower envelope endpoint times `scale`. -/
def envLo : ℤ := 592746050782
/-- Upper envelope endpoint times `scale`. -/
def envHi : ℤ := 592746050794

/-- `true` when the interval `[a, b]` contains no integer multiple of `m` (for `m > 0`). -/
def noMultiple (m a b : ℤ) : Bool := decide (b < (a + m - 1) / m * m)

/-- Interval-arithmetic certificate: with `y = scale·x ∈ [envLo, envHi]`, the quantity
`c₁·scale·y + c₂·y²` lies in `[s₁+s₂, t₁+t₂]`, and no multiple of `scale²` is in
`[-(t₁+t₂), -(s₁+s₂)]`, so `c₀·scale² = -(c₁·scale·y + c₂·y²)` is impossible. -/
def quadOK (c₁ c₂ : ℤ) : Bool :=
  (c₁ == 0 && c₂ == 0) ||
    noMultiple (scale ^ 2)
      (-(max (c₁ * scale * envLo) (c₁ * scale * envHi) + max (c₂ * envLo ^ 2) (c₂ * envHi ^ 2)))
      (-(min (c₁ * scale * envLo) (c₁ * scale * envHi) + min (c₂ * envLo ^ 2) (c₂ * envHi ^ 2)))

end SquareSite.ExactValue
