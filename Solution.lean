import Statements
import SquareSite.Core.BernoulliThreshold
import SquareSite.Lower.TwoStepLowerBound
import SquareSite.Upper.FreshAExploration

namespace OpenProblems.QEDE038

theorem critical_lower_bound : (5642 / 10000 : ℝ) ≤ pc := by
  rw [pc_eq_criticalProbability]
  exact SquareSite.Lower.TwoStepBound.threshold_lower_05642

theorem critical_upper_bound : pc ≤ 6198 / 10000 := by
  rw [pc_eq_criticalProbability]
  exact SquareSite.Upper.FreshAExploration.threshold_upper_freshA

end OpenProblems.QEDE038
