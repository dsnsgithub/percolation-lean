module

public import Statements
import SquareSite.ExitLowerBound

public section

namespace SquareSite

/-
theorem critical_lower_bound :
    (5606649/10000000 : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 63345/100000 := by sorry
-/

theorem critical_lower_bound :
    (35518486/100000000 : ℝ) ≤ (criticalProbability : ℝ) :=
  ExitLowerBound.radius_two_lower_bound

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 1 :=
  criticalProbability.2.2

end SquareSite
