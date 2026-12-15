module

public import SquareSite.Duality.Sum
public import SquareSite.Star.Results

public section

namespace SquareSite.Duality

open SquareSite.Comparison

/-- The site thresholds of the square lattice and its matching lattice sum to one. -/
theorem critical_sum : (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1 := by
  apply critical_sum_of_matching_tail
  intro p hp
  simpa only [Star.clusterTail_eq_matching] using Star.subcritical_scaled_tail p hp

end SquareSite.Duality
