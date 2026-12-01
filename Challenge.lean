module

public import Statements

/-! Rigorous bounds on the critical probability of site percolation on ℤ². -/

public section

namespace SquareSite

theorem critical_lower_bound :
    (5592361/10000000 : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 63345/100000 := by sorry

end SquareSite
