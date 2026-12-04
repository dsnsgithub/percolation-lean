module

public import Statements
import SquareSite.Lower.PairLowerBound
import SquareSite.Upper.FreshAExploration

public section

namespace SquareSite

theorem critical_lower_bound :
    (56275/100000 : ℝ) ≤ (criticalProbability : ℝ) :=
  Comparison.PairType.pair_lower_bound

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 6232267/10000000 :=
  Upper.FreshAExploration.threshold_upper_freshA

end SquareSite
