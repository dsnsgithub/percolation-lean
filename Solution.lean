module

public import Statements
import SquareSite.Lower.PairLowerBound
import SquareSite.Upper.Substitution4x4

public section

namespace SquareSite

theorem critical_lower_bound :
    (56275/100000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Comparison.PairType.pair_lower_bound

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 251/400 :=
  Upper.Substitution4x4.threshold_upper_substitution4x4

end SquareSite
