module

public import Statements
import SquareSite.Lower.TwoStepLowerBound
import SquareSite.Upper.DiffSub.Cert3x4

public section

namespace SquareSite

theorem critical_lower_bound :
    (5642/10000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Lower.TwoStepBound.threshold_lower_05642

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 3061/5000 :=
  Upper.DiffSub.Cert3x4.critical_upper_bound_3x4

end SquareSite
