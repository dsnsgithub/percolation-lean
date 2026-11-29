module

public import SquareSite.ClusterTail
public import SquareSite.Moments

/-! Finite-size error estimates for the factorial sums. The single-limit theorem
records the subcritical cluster-size estimate it uses as an explicit hypothesis. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval

namespace SquareSite

private theorem stopped_integrable (n k : ℕ) :
    Integrable (fun p : unitInterval ↦ stoppedProbability n p ^ k) :=
  ((stoppedProbability_continuous n).pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem stopped_pow_lower (k n : ℕ) (p : unitInterval) :
    1 - k * clusterTail n p ≤ stoppedProbability n p ^ k := by
  have h0 := (stoppedProbability_mem n p).1
  have h := mul_le_mul_of_nonneg_left (not_stopped_le_clusterTail n p) (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have b := one_add_mul_sub_le_pow (a := stoppedProbability n p) (by linarith) k
  linarith

/-- Both bounds hold at every finite depth. The lower bound uses a finite polynomial
at s. The upper bound uses the infinite-cluster density at t. -/
theorem moment_bounds (k n : ℕ) (s t : unitInterval) :
    (s : ℝ) * (1 - k * clusterTail n s) ≤ (moment k n : ℝ) ∧
    (moment k n : ℝ) ≤ (t : ℝ) + (1-t : ℝ) * (1-theta t)^k := by
  rw [moment_eq_integral]
  let a := 1 - k * clusterTail n s
  let b := (1 - theta t)^k
  have hL : ∀ p : unitInterval,
      (Iio s).indicator (fun _ ↦ a) p ≤ stoppedProbability n p ^ k := by
    intro p
    by_cases hp : p ∈ Iio s
    · rw [indicator_of_mem hp]
      refine le_trans ?_ (stopped_pow_lower k n p)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((clusterTail_mono n) (le_of_lt hp))
        (Nat.cast_nonneg k)) 1
    · rw [indicator_of_notMem hp]
      exact pow_nonneg (stoppedProbability_mem n p).1 _
  have hU : ∀ p : unitInterval, stoppedProbability n p ^ k ≤
      (Iio t).indicator (fun _ ↦ (1 : ℝ)) p + (Ici t).indicator (fun _ ↦ b) p := by
    intro p
    by_cases hp : p < t
    · simp only [indicator_of_mem (show p ∈ Iio t from hp),
        indicator_of_notMem (show p ∉ Ici t from hp.not_ge), add_zero]
      exact pow_le_one₀ (stoppedProbability_mem n p).1 (stoppedProbability_mem n p).2
    · simp only [indicator_of_notMem (show p ∉ Iio t from hp),
        indicator_of_mem (show p ∈ Ici t from le_of_not_gt hp), zero_add]
      exact pow_le_pow_left₀ (stoppedProbability_mem n p).1
        ((stoppedProbability_le_extinction n p).trans (sub_le_sub_left (theta_mono (le_of_not_gt hp)) 1)) _
  constructor
  · have h := integral_mono ((integrable_const a).indicator measurableSet_Iio)
        (stopped_integrable n k) hL
    simpa [integral_indicator_const, measurableSet_Iio, measureReal_def,
      ENNReal.toReal_ofReal s.2.1, a] using h
  · have h₁ := (integrable_const (μ := (volume : Measure unitInterval)) (1 : ℝ)).indicator
        (s := Iio t) measurableSet_Iio
    have h₂ := (integrable_const (μ := (volume : Measure unitInterval)) b).indicator
        (s := Ici t) measurableSet_Ici
    have h := integral_mono (stopped_integrable n k) (h₁.add h₂) hU
    simp only [Pi.add_apply] at h
    rw [integral_add h₁ h₂] at h
    simpa [integral_indicator_const, measurableSet_Iio, measurableSet_Ici, measureReal_def,
      ENNReal.toReal_ofReal t.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2), b] using h

/-- Any depth schedule obeys the upper limit bound when the number of copies diverges. -/
theorem moment_eventually_lt {t : unitInterval} (ht : criticalProbability < t)
    {a : ℝ} (ha : (t : ℝ) < a) (depth : ℕ → ℕ) :
    ∀ᶠ k in atTop, (moment k (depth k) : ℝ) < a := by
  obtain ⟨q, hq, hqt⟩ := sInf_lt_iff.mp ht
  have pos : 0 < theta t := lt_of_lt_of_le hq (theta_mono hqt.le)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (measureReal_le_one (μ := marks) (s := percolates t))) (sub_lt_self 1 pos)
  have hlim : Tendsto (fun k : ℕ ↦ (t : ℝ) + (1-t : ℝ) * (1-theta t)^k) atTop (𝓝 (t : ℝ)) := by
    simpa [theta] using tendsto_const_nhds.add (hpow.const_mul (1 - t : ℝ))
  filter_upwards [hlim.eventually_lt_const ha] with k hk
  exact lt_of_le_of_lt (moment_bounds k (depth k) t t).2 hk

/-- Aizenman–Barsky subcritical exponential cluster-size decay implies this hypothesis.
It is a hypothesis of the Lean statement, not an additional axiom. -/
theorem diagonal_limit_of_subcritical_tail
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (moment n n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := by
  have hlim : ∀ᵐ p : unitInterval, Tendsto (fun n : ℕ ↦ stoppedProbability n p ^ n) atTop
      (𝓝 ((Iio criticalProbability).indicator (1 : unitInterval → ℝ) p)) := by
    filter_upwards [volume.ae_ne criticalProbability] with p hp
    rcases hp.lt_or_gt with h | h
    · rw [indicator_of_mem (show p ∈ Iio criticalProbability from h)]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (show Tendsto (fun n : ℕ ↦ 1 - n * clusterTail n p) atTop (𝓝 1) by
          simpa using tendsto_const_nhds.sub (hsub p h)) tendsto_const_nhds
        (fun n ↦ stopped_pow_lower n n p)
      exact fun n ↦ pow_le_one₀ (stoppedProbability_mem n p).1 (stoppedProbability_mem n p).2
    · obtain ⟨q, hq, hqp⟩ := sInf_lt_iff.mp h
      have pos : 0 < theta p := lt_of_lt_of_le hq (theta_mono hqp.le)
      rw [indicator_of_notMem (show p ∉ Iio criticalProbability from not_lt.mpr h.le)]
      apply squeeze_zero (fun n ↦ pow_nonneg (stoppedProbability_mem n p).1 _)
        (fun n ↦ pow_le_pow_left₀ (stoppedProbability_mem n p).1 (stoppedProbability_le_extinction n p) _)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr measureReal_le_one) (sub_lt_self 1 pos)
  have lim := tendsto_integral_of_dominated_convergence (fun _ : unitInterval ↦ (1 : ℝ))
    (fun n ↦ ((stoppedProbability_continuous n).pow n).aestronglyMeasurable)
    (integrable_const (μ := (volume : Measure unitInterval)) 1) (fun n ↦ ?_) hlim
  · simpa [moment_eq_integral, integral_indicator_one measurableSet_Iio, measureReal_def,
      ENNReal.toReal_ofReal criticalProbability.2.1] using lim
  · apply ae_of_all
    intro p
    obtain ⟨h0, h1⟩ := stoppedProbability_mem n p
    exact (abs_of_nonneg (pow_nonneg h0 n)).le.trans (pow_le_one₀ h0 h1)

end SquareSite
