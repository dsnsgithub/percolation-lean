module

public import Statements
import SquareSite.Duality.Zhang
import SquareSite.Upper.MatchingBlock

public section

namespace SquareSite

theorem critical_lower_bound :
    (1/2 : ℝ) ≤ (criticalProbability : ℝ) :=
  Duality.half_le_critical

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 8123108/10000000 :=
  Comparison.threshold_upper_block.le

end SquareSite
