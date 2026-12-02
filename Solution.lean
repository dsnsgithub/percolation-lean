module

public import Statements
import SquareSite.Lower.TunedLowerBound
import SquareSite.Upper.MatchingBlock

public section

namespace SquareSite

theorem critical_lower_bound :
    (5592361/10000000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Comparison.DFS.tuned_lower_bound

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 8123108/10000000 :=
  Comparison.threshold_upper_block.le

end SquareSite
