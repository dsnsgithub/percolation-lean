module

public import Statements
import SquareSite.Lower.AlgebraicLowerBound
import SquareSite.Upper.Substitution4x4

public section

namespace SquareSite

theorem critical_lower_bound :
    (5626720542016875/10000000000000000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Comparison.TwoType.algebraic_lower_bound

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 251/400 :=
  Upper.Substitution4x4.threshold_upper_substitution4x4

end SquareSite
