import Statements
import SquareSite.Lower.TwoStepLowerBound
import SquareSite.Upper.Tile4x5.Upper4x5

namespace SquareSite

theorem critical_lower_bound :
    (5642/10000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Lower.TwoStepBound.threshold_lower_05642

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 5999621392/10000000000 :=
  Upper.Tile4x5.threshold_upper_4x5

end SquareSite
