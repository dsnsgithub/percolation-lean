module

public import SquareSite.Wired
public import SquareSite.ExitBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Integrate the finite-box differential inequality, then pass to the infinite
lattice. Every strictly subcritical parameter admits a finite exit certificate. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SquareSite

theorem exitCost_mono (d : Finset Site) (hd : (0,0) ∈ d) :
    Monotone (fun p : unitInterval ↦ exitCost d (p : ℝ)) := by
  intro p q hpq
  change exitCost d (p : ℝ) ≤ exitCost d (q : ℝ)
  rw [exitCost_eq_sum d hd, exitCost_eq_sum d hd]
  apply Finset.sum_le_sum
  intro x _
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u hu
  exact exits_mono d (insideCluster_mono d (fun z h ↦
    (show occupiedAt q u z = true from decide_eq_true ((show u z ≤ p from of_decide_eq_true h).trans hpq)))) hu

private theorem arm_nonneg (d : Finset Site) (p : unitInterval) : 0 ≤ armProbability d p := by
  classical
  rw [← maskMean_const d (p : ℝ) 0]
  apply maskMean_mono
  intro a _
  simp [armIndicator]; split <;> norm_num

private theorem no_escape_of_stops (p : unitInterval) (n : ℕ) (u : Ranks) (hs : stops (occupiedAt p u) n) :
    ¬ Escapes (ball (n+1)) ((ball (n+1)).filter (fun z ↦ occupiedAt p u z = true)) (0,0) := by
  let o := occupiedAt p u
  have inBall {v} (hr : Reach o v) : v ∈ ball n :=
    reached_mono_sites (o' := fun _ ↦ true) (fun _ _ ↦ rfl) n (mem_reached_of_stops hs hr)
  have impossible {v} (h : Escapes (ball (n+1)) ((ball (n+1)).filter (fun z ↦ o z = true)) v) :
      (v=(0,0) ∨ ∃ y, Reach o y ∧ v ∈ neighbors y) → False := by
    induction h with
    | outside hout =>
      rintro (rfl | ⟨y, hy, he⟩)
      · exact hout (origin_mem_ball _)
      · exact hout (by
          change _ ∈ reached (fun _ ↦ true) n ∪ _
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y, inBall hy, he⟩, rfl⟩))
    | @step v w hmem he _ ih =>
      intro h
      have hopen := (Finset.mem_filter.mp hmem).2
      have hv : Reach o v := by
        rcases h with rfl | ⟨y, hy, edge⟩
        · exact .origin hopen
        · exact .step hy edge hopen
      exact ih (Or.inr ⟨v,hv,he⟩)
  exact fun h ↦ impossible h (Or.inl rfl)

/-- Reaching a wired boundary at radius n+1 forces growth past step n. -/
theorem armProbability_le_tail (n : ℕ) (p : unitInterval) :
    armProbability (ball (n+1)) p ≤ clusterTail n p := by
  classical
  unfold armProbability armIndicator
  rw [maskMean_event, clusterTail_eq_measure]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u h
  exact (cluster_larger_iff n).mpr
    (card_reached_of_not_stops (fun hs ↦ no_escape_of_stops p n u hs h))

private theorem finite_arm_lower {c p : unitInterval} (hcp : c ≤ p) (hp : (p : ℝ) < 1)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ exitCost s (c : ℝ))
    (d : Finset Site) (hd : (0,0) ∈ d) :
    (p : ℝ) - c ≤ (1-(c : ℝ))*armProbability d p := by
  let f := armProbability d
  let g := fun x : ℝ ↦ (1-f x)/(1-x)
  have hder (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (maskMean_russo d (armIndicator d) x).choose_spec.1.differentiableAt.hasDerivAt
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
      have hi := arm_derivative_bound d hd t (fun s hs ↦ (hall s hs).trans (exitCost_mono s hs hcx))
      change 1 - f x ≤ (1-x)*deriv f x at hi
      change deriv (fun y ↦ (1-f y)/(1-y)) x ≤ 0
      rw [(gd x (hxp.trans_lt hp)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      linarith only [hi]
  have h := anti (left_mem_Icc.mpr hcp) (right_mem_Icc.mpr hcp) hcp
  have hc : (c : ℝ) < 1 := lt_of_le_of_lt hcp hp
  have mult := (div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hc)).mp h
  have hn := mul_nonneg (arm_nonneg d c) (sub_nonneg.mpr hp.le)
  change 0 ≤ f c * (1-(p:ℝ)) at hn
  change _ ≤ _ * f p
  linarith only [mult, hn]

/-- Site mean-field bound above any parameter at which all finite exit tests fail. -/
theorem mean_field_of_exit_costs (c p : unitInterval) (hcp : c ≤ p)
    (hall : ∀ d : Finset Site, (0,0) ∈ d → 1 ≤ exitCost d (c : ℝ)) :
    (p : ℝ) - c ≤ (1-(c : ℝ)) * theta p := by
  rcases lt_or_eq_of_le p.2.2 with hp | hp
  · apply ge_of_tendsto ((tendsto_clusterTail p).const_mul (1-(c : ℝ)))
    exact Eventually.of_forall fun n ↦ (finite_arm_lower hcp hp hall _ (origin_mem_ball (n+1))).trans
      (mul_le_mul_of_nonneg_left (armProbability_le_tail n p) (sub_nonneg.mpr c.2.2))
  · have h : p = 1 := Subtype.ext hp
    simp [h, theta_one]

/-- The infinite-cluster density has a linear lower bound throughout the supercritical interval. -/
theorem theta_mean_field (p : unitInterval) (hp : criticalProbability ≤ p) :
    (p : ℝ) - criticalProbability ≤ (1-(criticalProbability : ℝ)) * theta p :=
  mean_field_of_exit_costs _ _ hp critical_exitCost_ge_one

/-- A finite witness exists at exactly the strictly subcritical parameters. -/
theorem subcritical_iff_exit (p : unitInterval) :
    p < criticalProbability ↔ ∃ d : Finset Site, (0,0) ∈ d ∧ exitCost d (p : ℝ) < 1 := by
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨t,hpt,ht⟩ := exists_between hp
    have h := mean_field_of_exit_costs p t hpt.le hn
    have hz : theta t ≤ 0 := le_of_not_gt fun hpos ↦ ht.not_ge (sInf_le (s := {s | 0 < theta s}) hpos)
    exact (sub_pos.mpr (show (p : ℝ) < t from hpt)).not_ge
      (h.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p.2.2) hz))
  · rintro ⟨d, hd, h⟩
    refine lt_of_le_of_ne (finite_exit_criterion d hd p h).2 ?_
    rintro rfl
    exact h.not_ge (critical_exitCost_ge_one d hd)

/-- Subtracting the finite cluster tail from any test density gives a certified lower bound. -/
theorem density_sub_tail_le (n : ℕ) (p : unitInterval) :
    (p : ℝ) - clusterTail n p ≤ (criticalProbability : ℝ) := by
  have h0 : 0 ≤ theta p := measureReal_nonneg
  have higher : theta p ≤ clusterTail n p := by
    rw [clusterTail_eq_measure, theta, ← clusterSize_inter]
    exact measureReal_mono (iInter_subset _ n) (measure_ne_top _ _)
  rcases le_total p criticalProbability with h | h
  · linarith only [show (p : ℝ) ≤ criticalProbability from h, higher, h0]
  · have mf := theta_mean_field p h
    have m := mul_le_of_le_one_left h0 (sub_le_self 1 criticalProbability.2.1)
    linarith only [mf, m, higher]

end SquareSite
