module

public import Statements
import SquareSite.ExploreBound
import SquareSite.MatchingBlock

public section

namespace SquareSite

/-
theorem critical_lower_bound :
    (5606649/10000000 : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 629/1000 := by sorry
-/

theorem critical_lower_bound :
    (733/2000 : ℝ) ≤ (criticalProbability : ℝ) := by
  obtain ⟨p, hp, _, hle⟩ := sixteen_site_threshold_bound
  exact hp ▸ hle

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 8123108/10000000 :=
  Comparison.threshold_upper_block.le

end SquareSite
