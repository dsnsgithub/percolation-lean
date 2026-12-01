module

public import SquareSite.FiniteRange.Wired
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Integration of the differential inequality for any finite neighbourhood rule. -/

public section

open Set

namespace SquareSite.FiniteRange

private theorem arm_nonneg (N : Neighbours) (d : Finset Site) (p : unitInterval) : 0 ≤ armProbability N d p := by
  classical
  rw [← maskMean_const d (p : ℝ) 0]
  apply maskMean_mono
  intro a _
  simp [armIndicator]; split <;> norm_num

theorem finite_arm_lower (N : Neighbours) {c p : unitInterval} (hcp : c ≤ p) (hp : (p : ℝ) < 1)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ potential N s (c : ℝ))
    (d : Finset Site) (hd : (0,0) ∈ d) :
    (p : ℝ) - c ≤ (1-(c : ℝ))*armProbability N d p := by
  let f := armProbability N d
  let g := fun x : ℝ ↦ (1-f x)/(1-x)
  have hder (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (maskMean_russo d (armIndicator N d) x).choose_spec.1.differentiableAt.hasDerivAt
  have gd (x : ℝ) (hx : x < 1) :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hder x)).fun_div
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)) (sub_pos.mpr hx).ne'
  have anti : AntitoneOn g (Icc (c : ℝ) (p : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun x hx ↦ (gd x (hx.2.trans_lt hp)).continuousAt.continuousWithinAt
    · intro x hx
      exact (gd x ((interior_subset hx).2.trans_lt hp)).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨hcx, hxp⟩ := interior_subset hx
      let t : unitInterval := ⟨x, c.2.1.trans hcx, hxp.trans p.2.2⟩
      have hi := arm_derivative_bound N d hd t (fun s hs ↦ (hall s hs).trans (potential_mono N s hcx))
      change 1 - f x ≤ (1-x)*deriv f x at hi
      change deriv (fun y ↦ (1-f y)/(1-y)) x ≤ 0
      rw [(gd x (hxp.trans_lt hp)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      linarith only [hi]
  have h := anti (left_mem_Icc.mpr hcp) (right_mem_Icc.mpr hcp) hcp
  have hc : (c : ℝ) < 1 := lt_of_le_of_lt hcp hp
  have mult := (div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hc)).mp h
  have hn := mul_nonneg (arm_nonneg N d c) (sub_nonneg.mpr hp.le)
  change 0 ≤ f c * (1-(p:ℝ)) at hn
  change _ ≤ _ * f p
  linarith only [mult, hn]

end SquareSite.FiniteRange
