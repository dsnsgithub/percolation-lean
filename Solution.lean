module

public import Statements
import SquareSite.Lower.AlgebraicLowerBound
import SquareSite.Upper.CheckerboardUpper

public section

namespace SquareSite

theorem critical_lower_bound :
    (56267205/100000000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Comparison.TwoType.algebraic_lower_bound

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 65270365/100000000 :=
  Upper.Checkerboard.threshold_upper_checkerboard

theorem critical_irrational : Irrational (criticalProbability : ℝ) := by sorry

end SquareSite
