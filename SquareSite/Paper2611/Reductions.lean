module

public import SquareSite.LayerModel
import SquareSite.Layers
import Mathlib.Tactic.Linarith

/-! How Theorem 1 of 2611.01212v1 would follow from its infinite-lattice inputs.
Neither hypothesis below is proved in this repository. -/

public section

namespace SquareSite.Paper2611

open SquareSite.Comparison

/-- Lower half of Theorem 1, conditional on Russo's matching identity (`hdual`) and on the
exploration transfer of Lemma 2.4 plus the root estimate (`htransfer`). -/
theorem lower_bound_conditional (q p : unitInterval) (hq : (q : ℝ) = 11171/20000)
    (hp : (p : ℝ) = 8829/20000)
    (hdual : (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1)
    (htransfer : 0 < theta q → 0 < layerTheta p) :
    (11171/20000 : ℝ) ≤ (criticalProbability : ℝ) := by
  have := lower_of_layer_transfer q p (by rw [hq, hp]; norm_num) hdual htransfer
  rw [← hq]; exact this

/-- Last step of Section 3.3: percolation at density `u` gives `p_c ≤ u`. -/
theorem critical_le_of_theta_pos (u : unitInterval) (h : 0 < theta u) :
    criticalProbability ≤ u :=
  sInf_le (s := {s | 0 < theta s}) h

end SquareSite.Paper2611
