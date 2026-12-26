module

public import SquareSite.Duality.Zhang
public import SquareSite.Duality.StarCrossing
public import SquareSite.Upper.Susceptibility

/-! Joint subcriticality would force both complementary crossing probabilities
to tend to zero. The reverse inequality is the uniqueness argument of Zhang. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace SquareSite.Duality

open SquareSite.Comparison

theorem critical_sum_of_matching_tail
    (h : ∀ p < matchingCritical, Tendsto
      (fun n : ℕ ↦ (n : ℝ) * marks.real (matchingSizeEvent p n)) atTop (𝓝 0)) :
    (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1 := by
  apply le_antisymm _ one_le_critical_add_matching_of_uniqueness
  exact critical_add_matching_le_one_of_tail subcritical_scaled_tail
    (fun p hp ↦ starCrossProb_tendsto_zero p (h p hp))

end SquareSite.Duality
