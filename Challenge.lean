module

public import Statements
public import Mathlib.NumberTheory.Real.Irrational

/-! Rigorous bounds on the critical probability of site percolation on ℤ². -/

public section

namespace SquareSite

theorem critical_lower_bound :
    (56267205/100000000 : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem critical_upper_bound :
    (criticalProbability : ℝ) ≤ 65270365/100000000 := by sorry

theorem critical_irrational : Irrational (criticalProbability : ℝ) := by sorry

end SquareSite
