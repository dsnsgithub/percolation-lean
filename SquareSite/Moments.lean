module

public import SquareSite.FiniteClusters
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval

namespace SquareSite

private theorem beta_integral (a b : ℕ) :
    (∫ p : unitInterval, (p : ℝ) ^ a * (1 - p : ℝ) ^ b) = (weight a b : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [integral_subtype measurableSet_Icc (fun p : ℝ ↦ p ^ a), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
    simp [weight, Nat.factorial_succ, Nat.factorial_ne_zero, div_eq_mul_inv]
  | succ b ih =>
    have integrableTerm (i j : ℕ) :
        Integrable (fun p : unitInterval ↦ (p : ℝ) ^ i * (1 - p : ℝ) ^ j) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ p : unitInterval, ((p : ℝ) ^ a * (1 - p : ℝ) ^ b -
              (p : ℝ) ^ (a + 1) * (1 - p : ℝ) ^ b) := by
            apply integral_congr_ae
            exact ae_of_all _ fun p ↦ by simp only [pow_succ]; ring
      _ = (weight a b : ℝ) - (weight (a + 1) b : ℝ) := by
            rw [integral_sub (integrableTerm a b) (integrableTerm (a + 1) b), ih, ih]
      _ = _ := by
            norm_cast
            unfold weight
            rw [show a + 1 + b = a + b + 1 by omega,
                show a + (b + 1) = a + b + 1 by omega,
                Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b]
            push_cast
            field_simp
            ring

/-- A finite rational factorial sum integrates the k-th power of the stopped probability. -/
theorem moment_eq_integral (k n : ℕ) :
    (moment k n : ℝ) = ∫ p : unitInterval, stoppedProbability n p ^ k := by
  have hexp (p : unitInterval) : stoppedProbability n p ^ k =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ stoppedMasks n),
        (p : ℝ) ^ openCount a * (1 - p : ℝ) ^ closedCount n a := by
    rw [stoppedProbability, Finset.sum_pow']
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    rfl
  simp_rw [hexp]
  rw [integral_finsetSum]
  · simp [moment, beta_integral]
  · intro a _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)

private noncomputable def limitingMoment (k : ℕ) : ℝ :=
  ∫ p : unitInterval, (1 - theta p) ^ k

private theorem inner_limit (k : ℕ) :
    Tendsto (fun n ↦ (moment k n : ℝ)) atTop (𝓝 (limitingMoment k)) := by
  simp_rw [moment_eq_integral]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
  · exact fun n ↦ ((stoppedProbability_continuous n).pow k).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro p
    obtain ⟨h0, h1⟩ := stoppedProbability_mem n p
    exact (abs_of_nonneg (pow_nonneg h0 k)).le.trans (pow_le_one₀ h0 h1)
  · exact ae_of_all _ fun p ↦ (tendsto_stoppedProbability p).pow k

private theorem outer_limit : Tendsto limitingMoment atTop (𝓝 (criticalProbability : ℝ)) := by
  have hlim : ∀ᵐ p : unitInterval, Tendsto (fun k : ℕ ↦ (1 - theta p) ^ k) atTop
      (𝓝 ((Iio criticalProbability).indicator (1 : unitInterval → ℝ) p)) := by
    filter_upwards [volume.ae_ne criticalProbability] with p hp
    rcases hp.lt_or_gt with h | h
    · have hz : theta p = 0 := by
        have hu : ¬ 0 < theta p := fun hh ↦ h.not_ge (sInf_le (s := {p | 0 < theta p}) hh)
        exact le_antisymm (le_of_not_gt hu) measureReal_nonneg
      rw [Set.indicator_of_mem (show p ∈ Iio criticalProbability from h)]
      simp [hz]
    · obtain ⟨q, hq, hqp⟩ := sInf_lt_iff.mp h
      have pos : 0 < theta p := lt_of_lt_of_le hq (theta_mono hqp.le)
      rw [Set.indicator_of_notMem (not_lt.mpr h.le)]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr (measureReal_le_one (μ := marks))) (sub_lt_self 1 pos)
  have lim := tendsto_integral_of_dominated_convergence (fun _ : unitInterval ↦ (1 : ℝ))
    (fun k ↦ ((measurable_const.sub theta_mono.measurable).pow_const k).aestronglyMeasurable)
    (integrable_const (μ := (volume : Measure unitInterval)) 1) (fun k ↦ ?_) hlim
  · change Tendsto (fun k ↦ ∫ p : unitInterval, (1 - theta p) ^ k) atTop _
    simpa [integral_indicator_one measurableSet_Iio, measureReal_def,
      ENNReal.toReal_ofReal criticalProbability.2.1] using lim
  · apply ae_of_all
    intro p
    have h0 : 0 ≤ 1 - theta p := sub_nonneg.mpr measureReal_le_one
    have h1 : 1 - theta p ≤ 1 := sub_le_self _ measureReal_nonneg
    exact (abs_of_nonneg (pow_nonneg h0 k)).le.trans (pow_le_one₀ h0 h1)

/-- Both limits exist in the specified order. -/
theorem moment_limits : ∃ f : ℕ → ℝ,
    (∀ k, Tendsto (fun n ↦ (moment k n : ℝ)) atTop (𝓝 (f k))) ∧
    Tendsto f atTop (𝓝 (criticalProbability : ℝ)) :=
  ⟨limitingMoment, inner_limit, outer_limit⟩

theorem critical_eq_moment_limit : (criticalProbability : ℝ) =
    limUnder atTop (fun k ↦ limUnder atTop (fun n ↦ (moment k n : ℝ))) := by
  simp_rw [(inner_limit _).limUnder_eq]
  exact outer_limit.limUnder_eq.symm

end SquareSite
