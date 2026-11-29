module

public import SquareSite.ComparisonLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace SquareSite.Comparison

theorem slack_eq (q : ℝ) : slack q = -polynomial q / 708 := by
  unfold slack jointEvent polynomial
  ring

private theorem polynomial_mono : StrictMonoOn polynomial (Icc (1/2 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by unfold polynomial; fun_prop)
  intro x hx
  obtain ⟨hl, hr⟩ := interior_subset hx
  have hx0 : 0 ≤ x := le_trans (by norm_num) hl
  have hgap : 0 ≤ 1 - x := sub_nonneg.mpr hr
  have identity : deriv polynomial x =
      (1891*x - 642) + 875*x^6 + (1-x)*(3509*x + 11453*x^2 + 625*x^3 + 1500*x^3*(1+x)) := by
    unfold polynomial
    simp (disch := fun_prop) only [deriv_sub_const, deriv_fun_add,
      deriv_fun_sub, deriv_const_mul_field, deriv_pow_field, deriv_const_mul_id]
    ring
  rw [identity]
  have base : 0 < 1891*x - 642 := by linarith
  positivity

/-- The certificate isolates a unique root. Its required local test fails throughout the
remaining physical interval to the right of that root. -/
theorem sharp_row_endpoint : ∃! a : ℝ, a ∈ Ioo (55921/100000 : ℝ) (55922/100000) ∧
    polynomial a = 0 ∧ slack a = 0 ∧ ∀ q ∈ Ioc a 1, slack q < 0 := by
  have hl : polynomial (55921/100000) < 0 := by norm_num [polynomial]
  have hr : 0 < polynomial (55922/100000) := by norm_num [polynomial]
  obtain ⟨a, ha, hzero⟩ :=
    intermediate_value_Icc (by norm_num : (55921/100000 : ℝ) ≤ 55922/100000)
      (f := polynomial) (by unfold polynomial; fun_prop) ⟨hl.le, hr.le⟩
  have hi : a ∈ Ioo (55921/100000 : ℝ) (55922/100000) := by
    exact ⟨lt_of_le_of_ne ha.1 (fun h ↦ hl.ne (h ▸ hzero)),
           lt_of_le_of_ne ha.2 (fun h ↦ hr.ne' (h ▸ hzero))⟩
  have within (x : ℝ) (hx : x ∈ Ioo (55921/100000 : ℝ) (55922/100000)) :
      x ∈ Icc (1/2 : ℝ) 1 := ⟨le_trans (by norm_num) hx.1.le, le_trans hx.2.le (by norm_num)⟩
  refine ⟨a, ⟨hi, hzero, by rw [slack_eq, hzero]; norm_num, ?_⟩, ?_⟩
  · intro q hq
    have hpos := polynomial_mono (within a hi) ⟨(within a hi).1.trans hq.1.le, hq.2⟩ hq.1
    rw [slack_eq]
    linarith
  · intro b hb
    exact polynomial_mono.injOn (within b hb.1) (within a hi) (hb.2.1.trans hzero.symm)

/-- Even arbitrary thinning of natural successes cannot dominate a Bernoulli(q) marginal
on this edge unless 3q² ≤ 1. -/
theorem thinning_ceiling {q rW rS rC : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hW : rW ≤ 1) (hS : rS ≤ 1) (hC : rC ≤ 1)
    (hdom : (1+q)*q ≤ singleEdgeMass q rW rS rC) : 3*q^2 ≤ 1 := by
  have hp : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  have hu : 0 ≤ 1-q^2 := sub_nonneg.mpr (pow_le_one₀ hq.1 hq.2)
  have hmax : singleEdgeMass q rW rS rC ≤ singleEdgeMass q 1 1 1 :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hW (mul_nonneg hq.1 hp))
      (mul_le_mul_of_nonneg_left hS (mul_nonneg hq.1 hu)))
      (mul_le_mul_of_nonneg_left hC (mul_nonneg hp hu))
  have h := hdom.trans hmax
  unfold singleEdgeMass at h
  linarith only [show (1+q)*q ≤ (1-q)*(1+2*q) by convert h using 1; ring]

end SquareSite.Comparison
