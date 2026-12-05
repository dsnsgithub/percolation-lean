module

public import Statements
import SquareSite.Lower.TwoStepLowerBound
import SquareSite.Upper.FreshAExploration

public section

namespace SquareSite

theorem critical_lower_bound :
    (5642/10000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Lower.TwoStepBound.threshold_lower_05642

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 6198/10000 :=
  Upper.FreshAExploration.threshold_upper_freshA

end SquareSite
