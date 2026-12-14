import Statements
import SquareSite.V4.Bounds

namespace SquareSite

theorem critical_lower_bound :
    (1603822590943/2708087545455 : ℝ) ≤ (criticalProbability : ℝ) :=
  V4.enclosure.1

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 17698637349997/29834498999995 :=
  V4.enclosure.2

end SquareSite
