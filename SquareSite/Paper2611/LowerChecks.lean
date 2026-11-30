module

public import SquareSite.Paper2611.LowerModel
import Mathlib.Algebra.Order.Ring.Rat

/-! Exact rational checks of the finite claims in Section 2 of 2611.01212v1. -/

public section

namespace SquareSite.Paper2611

open SquareSite.Comparison.Local

/-- Every scalar inequality in the proof of Lemma 2.3 holds at the paper's constants. -/
theorem scalar_certificate : scalarCertificate q₀ d₀ γ₀ T₀ Z₀ M₀ N₀ := by decide +kernel

theorem input_floor_value : min M₀ (γ₀*N₀) = 3453453/12500000 := by decide +kernel

/-- The first row of the last column of the table in Lemma 2.3, as printed in the paper. -/
theorem table_first_row : F q₀ (a q₀ γ₀ * Z₀) (Bstar q₀ d₀) =
    575162746015891485151323/1402509817889376385151323 := by
  -- Two order comparisons instead of `DecidableEq ℚ`; the external checker nanoda
  -- overflows its stack on the latter for these numbers.
  have h : F q₀ (a q₀ γ₀ * Z₀) (Bstar q₀ d₀) ≤ 575162746015891485151323/1402509817889376385151323 ∧
      575162746015891485151323/1402509817889376385151323 ≤ F q₀ (a q₀ γ₀ * Z₀) (Bstar q₀ d₀) := by
    decide +kernel
  exact le_antisymm h.1 h.2

/-- The five shapes have 1, 1, 4, 4, 18 nontrivial upward-closed events. -/
theorem upper_event_counts :
    (⟨0,true⟩ : Shape).upperEvents.card = 1 ∧ (⟨1,false⟩ : Shape).upperEvents.card = 1 ∧
    (⟨1,true⟩ : Shape).upperEvents.card = 4 ∧ (⟨2,false⟩ : Shape).upperEvents.card = 4 ∧
    (⟨2,true⟩ : Shape).upperEvents.card = 18 := by decide +kernel

/-- All finite comparisons of Section 2.3 hold exactly at q = 11171/20000. -/
theorem lower_certificate : lowerCertificate q₀ d₀ γ₀ M₀ N₀ := by decide +kernel

/-- The binding comparison: the event that at least one of two majority children
succeeds, at the input `v = M`, has normalised margin exactly the paper's value. -/
theorem binding_margin : eitherMajority ∈ (⟨2,false⟩ : Shape).upperEvents ∧
    margin q₀ d₀ γ₀ M₀ ⟨2,false⟩ eitherMajority / (1 + q₀*M₀) =
      14394176127638528447/131099282080000000000000000 ∧
    (1-q₀)^2 - (q₀^3 + q₀^4*(q₀*M₀ + (1-q₀)))/(1+q₀*M₀) =
      14394176127638528447/131099282080000000000000000 := by
  have h₁ : eitherMajority ∈ (⟨2,false⟩ : Shape).upperEvents := by decide +kernel
  have h₂ : margin q₀ d₀ γ₀ M₀ ⟨2,false⟩ eitherMajority / (1 + q₀*M₀) ≤
      14394176127638528447/131099282080000000000000000 ∧
      14394176127638528447/131099282080000000000000000 ≤
        margin q₀ d₀ γ₀ M₀ ⟨2,false⟩ eitherMajority / (1 + q₀*M₀) := by decide +kernel
  have h₃ : (1-q₀)^2 - (q₀^3 + q₀^4*(q₀*M₀ + (1-q₀)))/(1+q₀*M₀) ≤
      14394176127638528447/131099282080000000000000000 ∧
      14394176127638528447/131099282080000000000000000 ≤
        (1-q₀)^2 - (q₀^3 + q₀^4*(q₀*M₀ + (1-q₀)))/(1+q₀*M₀) := by decide +kernel
  exact ⟨h₁, le_antisymm h₂.1 h₂.2, le_antisymm h₃.1 h₃.2⟩

/-- No other comparison has a smaller normalised margin. -/
theorem binding_margin_minimal : ∀ s ∈ shapes, ∀ U ∈ s.upperEvents,
    ∀ v ∈ ({inputLow γ₀ M₀ N₀ s.majority, 1} : Finset ℚ),
      (14394176127638528447/131099282080000000000000000 : ℚ) ≤ margin q₀ d₀ γ₀ v s U / (1 + q₀*v) := by
  decide +kernel

end SquareSite.Paper2611
