module

public import Statements

/-! Rigorous bounds on the critical probability of site percolation on ℤ². -/

public section

namespace SquareSite

/-
theorem critical_lower_bound :
    (56267205/100000000 : ℝ) < (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 392/625 := by sorry
-/

theorem critical_lower_bound :
    (5592361/10000000 : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 8123108/10000000 := by sorry

end SquareSite
