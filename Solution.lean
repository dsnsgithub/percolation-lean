module

public import Statements
import SquareSite.Lower.TunedLowerBound
import SquareSite.Upper.Substitution2x2

public section

namespace SquareSite

theorem critical_lower_bound :
    (5592361/10000000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Comparison.DFS.tuned_lower_bound

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 679493/1000000 :=
  Upper.threshold_upper_substitution2x2

end SquareSite
