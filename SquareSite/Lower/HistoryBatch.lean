module

public import SquareSite.Lower.History
public import SquareSite.Core.Base
public import Mathlib.Data.Rat.Cast.Lemmas

/-! The kernel-checked local transports of `Transports.lean` are valid batch tables for
the abstract history coupling, with slots numbered `0, …, m+k-1`. -/

public section

namespace SquareSite.History

open Finset Comparison.Local

/-- A monotone transport whose rows are the independent Bernoulli(q) slot law satisfies
the three local conditions of `WellFormed` on the slot batch `range (m+k)`. -/
theorem batch_table_of_transport (q : ℚ) (s : Shape) (cols : Mask → ℝ) (w : Mask → Mask → ℝ)
    (hw : MaskTransport s (fun x ↦ (independentMass q s x : ℝ)) cols w) :
    (∀ ξ ∈ (range (s.majority + s.minority.toNat)).powerset,
      ∑ y ∈ (range (s.majority + s.minority.toNat)).powerset, w ξ y =
        prodMass (q : ℝ) (range (s.majority + s.minority.toNat)) ξ) ∧
    (∀ ξ y, w ξ y ≠ 0 → ξ ⊆ y) ∧ (∀ ξ y, 0 ≤ w ξ y) := by
  refine ⟨fun ξ hξ ↦ ?_, fun ξ y h ↦ ?_, hw.nonneg⟩
  · have := hw.row_sum ξ hξ
    simp only [Shape.masks] at this
    rw [this, prodMass_eq _ (mem_powerset.mp hξ), card_sdiff_of_subset (mem_powerset.mp hξ),
      card_range]
    simp only [independentMass, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
  · by_contra hn
    exact h (hw.supported ξ y fun ⟨_, _, hs⟩ ↦ hn hs)

end SquareSite.History
