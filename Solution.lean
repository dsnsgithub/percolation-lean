module

public import Statements
import SquareSite.Lower.TwoStepLowerBound
import SquareSite.Upper.FreshAExploration

public section

namespace SquareSite

theorem critical_lower_bound :
    (564/1000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Lower.TwoStepBound.threshold_lower_0564

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 6199/10000 :=
  Upper.FreshAExploration.threshold_upper_freshA

end SquareSite
