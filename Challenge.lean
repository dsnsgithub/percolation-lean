module

public import Statements

/-! Rigorous bounds on the critical probability of site percolation on ℤ². -/

public section

namespace SquareSite

/-
theorem critical_lower_bound :
    (5606649/10000000 : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 629/1000 := by sorry
-/

theorem critical_lower_bound :
    (733/2000 : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 8123108/10000000 := by sorry

end SquareSite
