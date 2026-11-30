module

public import SquareSite.LocalTests
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SquareSite.Comparison.Local

def independentMass (q : ℚ) (s : Shape) (x : Mask) : ℚ :=
  q^x.card * (1-q)^(s.majority + s.minority.toNat - x.card)

def recordBase (q h : ℚ) (s : Shape) (y : Mask) (cfg : Settings) : ℚ :=
  q * maskMass q h s y .weak cfg + (1-q) * maskMass q h s y .both cfg

def recordSlope (q h : ℚ) (s : Shape) (y : Mask) (cfg : Settings) : ℚ :=
  q * maskMass q h s y .strong cfg

/-- Recorded mask probability at real input v, using parent weights q, qv, 1-q. -/
noncomputable def observedMass (q h : ℚ) (s : Shape) (v : ℝ) (y : Mask) (cfg : Settings) : ℝ :=
  ((recordBase q h s y cfg : ℝ) + v * (recordSlope q h s y cfg : ℝ)) / (1 + (q : ℝ)*v)

/-- Rows are comparison masks and columns are recorded masks. A positive entry
requires every comparison success to be present in the recorded mask. -/
structure MaskTransport {R : Type*} [AddCommMonoid R] [Preorder R] (s : Shape)
    (rows cols : Mask → R) (mass : Mask → Mask → R) : Prop where
  nonneg : ∀ i j, 0 ≤ mass i j
  supported : ∀ i j, ¬ (i ∈ s.masks ∧ j ∈ s.masks ∧ i ⊆ j) → mass i j = 0
  row_sum : ∀ i ∈ s.masks, ∑ j ∈ s.masks, mass i j = rows i
  col_sum : ∀ j ∈ s.masks, ∑ i ∈ s.masks, mass i j = cols j

end SquareSite.Comparison.Local
