module

public import SquareSite.Diagonal
public import SquareSite.EnclosureModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Monotonicity of the factorial sums, the inf-sup formula for the threshold, an
unconditional upper half for every schedule, a general schedule theorem, and a
finite inner-error bound. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval

namespace SquareSite

private theorem stopped_integrable_aux (n k : ℕ) :
    Integrable (fun p : unitInterval ↦ stoppedProbability n p ^ k) :=
  ((stoppedProbability_continuous n).pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem extinction_mem (p : unitInterval) : 0 ≤ 1 - theta p ∧ 1 - theta p ≤ 1 :=
  ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self _ measureReal_nonneg⟩

private theorem extinction_integrable (k : ℕ) :
    Integrable (fun p : unitInterval ↦ (1 - theta p) ^ k) :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_const.sub theta_mono.measurable).pow_const k).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      obtain ⟨h0, h1⟩ := extinction_mem p
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
      exact pow_le_one₀ h0 h1)

theorem theta_eq_zero_of_lt_critical {p : unitInterval} (h : p < criticalProbability) :
    theta p = 0 := by
  have hu : ¬ 0 < theta p := fun hh ↦ h.not_ge (sInf_le (s := {p | 0 < theta p}) hh)
  exact le_antisymm (le_of_not_gt hu) measureReal_nonneg

theorem theta_pos_of_critical_lt {p : unitInterval} (h : criticalProbability < p) :
    0 < theta p := by
  obtain ⟨q, hq, hqp⟩ := sInf_lt_iff.mp h
  exact lt_of_lt_of_le hq (theta_mono hqp.le)

theorem stoppedProbability_mono_depth (p : unitInterval) :
    Monotone (fun n ↦ stoppedProbability n p) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [stoppedProbability_eq_measure]
  exact measureReal_mono (show stoppedEvent p i ⊆ stoppedEvent p (i+1) from fun _ h ↦ stops_succ h)

/-- The factorial sums increase with the search depth. -/
theorem moment_mono_depth (k : ℕ) : Monotone (fun n ↦ moment k n) := by
  intro n m h
  have : (moment k n : ℝ) ≤ moment k m := by
    rw [moment_eq_integral, moment_eq_integral]
    exact integral_mono (stopped_integrable_aux n k) (stopped_integrable_aux m k) fun p ↦
      pow_le_pow_left₀ (stoppedProbability_mem n p).1 (stoppedProbability_mono_depth p h) k
  exact_mod_cast this

/-- The factorial sums decrease with the number of copies. -/
theorem moment_anti_power (n : ℕ) : Antitone (fun k ↦ moment k n) := by
  intro k l h
  have : (moment l n : ℝ) ≤ moment k n := by
    rw [moment_eq_integral, moment_eq_integral]
    exact integral_mono (stopped_integrable_aux n l) (stopped_integrable_aux n k) fun p ↦
      pow_le_pow_of_le_one (stoppedProbability_mem n p).1 (stoppedProbability_mem n p).2 h
  exact_mod_cast this

/-- Every finite factorial sum lies below the corresponding extinction moment. -/
theorem moment_le_extinction_moment (k n : ℕ) :
    (moment k n : ℝ) ≤ ∫ p : unitInterval, (1 - theta p) ^ k := by
  rw [moment_eq_integral]
  exact integral_mono (stopped_integrable_aux n k) (extinction_integrable k) fun p ↦
    pow_le_pow_left₀ (stoppedProbability_mem n p).1 (stoppedProbability_le_extinction n p) k

/-- Every extinction moment lies above the threshold. -/
theorem critical_le_extinction_moment (k : ℕ) :
    (criticalProbability : ℝ) ≤ ∫ p : unitInterval, (1 - theta p) ^ k := by
  have hI := (integrable_const (μ := (volume : Measure unitInterval)) (1 : ℝ)).indicator
    (s := Iio criticalProbability) measurableSet_Iio
  have h := integral_mono hI (extinction_integrable k) (fun p ↦ by
    by_cases hp : p ∈ Iio criticalProbability
    · rw [indicator_of_mem hp, theta_eq_zero_of_lt_critical hp]
      simp
    · rw [indicator_of_notMem hp]
      exact pow_nonneg (extinction_mem p).1 k)
  simpa [integral_indicator_const, measurableSet_Iio, measureReal_def,
    ENNReal.toReal_ofReal criticalProbability.2.1] using h

theorem extinction_moment_anti :
    Antitone (fun k : ℕ ↦ ∫ p : unitInterval, (1 - theta p) ^ k) := by
  intro k l h
  exact integral_mono (extinction_integrable l) (extinction_integrable k) fun p ↦
    pow_le_pow_of_le_one (extinction_mem p).1 (extinction_mem p).2 h

theorem extinction_inner_limit (k : ℕ) :
    Tendsto (fun n ↦ (moment k n : ℝ)) atTop (𝓝 (∫ p : unitInterval, (1 - theta p) ^ k)) := by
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

theorem extinction_outer_limit :
    Tendsto (fun k : ℕ ↦ ∫ p : unitInterval, (1 - theta p) ^ k) atTop
      (𝓝 (criticalProbability : ℝ)) := by
  have hlim : ∀ᵐ p : unitInterval, Tendsto (fun k : ℕ ↦ (1 - theta p) ^ k) atTop
      (𝓝 ((Iio criticalProbability).indicator (1 : unitInterval → ℝ) p)) := by
    filter_upwards [volume.ae_ne criticalProbability] with p hp
    rcases hp.lt_or_gt with h | h
    · rw [Set.indicator_of_mem (show p ∈ Iio criticalProbability from h)]
      simp [theta_eq_zero_of_lt_critical h]
    · rw [Set.indicator_of_notMem (not_lt.mpr h.le)]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (extinction_mem p).1
        (sub_lt_self 1 (theta_pos_of_critical_lt h))
  have lim := tendsto_integral_of_dominated_convergence (fun _ : unitInterval ↦ (1 : ℝ))
    (fun k ↦ (extinction_integrable k).aestronglyMeasurable)
    (integrable_const (μ := (volume : Measure unitInterval)) 1) (fun k ↦ ?_) hlim
  · simpa [integral_indicator_one measurableSet_Iio, measureReal_def,
      ENNReal.toReal_ofReal criticalProbability.2.1] using lim
  · apply ae_of_all
    intro p
    obtain ⟨h0, h1⟩ := extinction_mem p
    exact (abs_of_nonneg (pow_nonneg h0 k)).le.trans (pow_le_one₀ h0 h1)

/-- The inner supremum is the extinction moment. -/
theorem iSup_moment (k : ℕ) :
    (⨆ n, (moment k n : ℝ)) = ∫ p : unitInterval, (1 - theta p) ^ k := by
  have hmono : Monotone (fun n ↦ (moment k n : ℝ)) := fun a b h ↦ by
    have := moment_mono_depth k h
    simp only at this ⊢
    exact_mod_cast this
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono
    ⟨_, by rintro _ ⟨n, rfl⟩; exact moment_le_extinction_moment k n⟩) (extinction_inner_limit k)

/-- The threshold is an infimum of suprema of explicit rationals. The inner sequence
increases in n and the outer sequence decreases in k. -/
theorem critical_eq_iInf_iSup :
    (criticalProbability : ℝ) = ⨅ k, ⨆ n, (moment k n : ℝ) := by
  simp_rw [iSup_moment]
  exact tendsto_nhds_unique extinction_outer_limit (tendsto_atTop_ciInf extinction_moment_anti
    ⟨_, by rintro _ ⟨k, rfl⟩; exact critical_le_extinction_moment k⟩)

/-- Upper half without any hypothesis, uniformly in the depth. -/
theorem moment_uniform_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, ∀ n, (moment k n : ℝ) < criticalProbability + ε := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (extinction_outer_limit.eventually (gt_mem_nhds (show (criticalProbability : ℝ) <
      criticalProbability + ε by linarith)))
  exact ⟨K, fun k hk n ↦ (moment_le_extinction_moment k n).trans_lt (hK k hk)⟩

private theorem stopped_pow_lower_aux (k n : ℕ) (p : unitInterval) :
    1 - k * clusterTail n p ≤ stoppedProbability n p ^ k := by
  have h0 := (stoppedProbability_mem n p).1
  have h := mul_le_mul_of_nonneg_left (not_stopped_le_clusterTail n p)
    (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have b := one_add_mul_sub_le_pow (a := stoppedProbability n p) (by linarith) k
  linarith

/-- A general schedule theorem. The diagonal theorem is the case `κ = id`. -/
theorem moment_schedule_limit (κ : ℕ → ℕ) (hκ : Tendsto κ atTop atTop)
    (htail : ∀ p < criticalProbability,
      Tendsto (fun n : ℕ ↦ (κ n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (moment (κ n) n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := by
  have hlim : ∀ᵐ p : unitInterval, Tendsto (fun n : ℕ ↦ stoppedProbability n p ^ κ n) atTop
      (𝓝 ((Iio criticalProbability).indicator (1 : unitInterval → ℝ) p)) := by
    filter_upwards [volume.ae_ne criticalProbability] with p hp
    rcases hp.lt_or_gt with h | h
    · rw [indicator_of_mem (show p ∈ Iio criticalProbability from h)]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (show Tendsto (fun n : ℕ ↦ 1 - κ n * clusterTail n p) atTop (𝓝 1) by
          simpa using tendsto_const_nhds.sub (htail p h)) tendsto_const_nhds
        (fun n ↦ stopped_pow_lower_aux (κ n) n p)
      exact fun n ↦ pow_le_one₀ (stoppedProbability_mem n p).1 (stoppedProbability_mem n p).2
    · rw [indicator_of_notMem (show p ∉ Iio criticalProbability from not_lt.mpr h.le)]
      apply squeeze_zero (fun n ↦ pow_nonneg (stoppedProbability_mem n p).1 _)
        (fun n ↦ pow_le_pow_left₀ (stoppedProbability_mem n p).1
          (stoppedProbability_le_extinction n p) _)
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (extinction_mem p).1
        (sub_lt_self 1 (theta_pos_of_critical_lt h))).comp hκ
  have lim := tendsto_integral_of_dominated_convergence (fun _ : unitInterval ↦ (1 : ℝ))
    (fun n ↦ ((stoppedProbability_continuous n).pow (κ n)).aestronglyMeasurable)
    (integrable_const (μ := (volume : Measure unitInterval)) 1) (fun n ↦ ?_) hlim
  · simpa [moment_eq_integral, integral_indicator_one measurableSet_Iio, measureReal_def,
      ENNReal.toReal_ofReal criticalProbability.2.1] using lim
  · apply ae_of_all
    intro p
    obtain ⟨h0, h1⟩ := stoppedProbability_mem n p
    exact (abs_of_nonneg (pow_nonneg h0 _)).le.trans (pow_le_one₀ h0 h1)

private theorem beta_integral_aux (a b : ℕ) :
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

theorem clusterTail_continuous (n : ℕ) : Continuous (clusterTail n) := by
  unfold clusterTail
  fun_prop

private theorem clusterTail_integrable (n : ℕ) : Integrable (clusterTail n) :=
  (clusterTail_continuous n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral of the cluster-size polynomial is an explicit rational. -/
theorem tailMoment_eq_integral (n : ℕ) :
    (tailMoment n : ℝ) = ∫ p : unitInterval, clusterTail n p := by
  unfold clusterTail
  rw [integral_finsetSum]
  · simp [tailMoment, beta_integral_aux]
  · intro a _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)

private theorem theta_integrable : Integrable theta :=
  (integrable_const (1 : ℝ)).mono' theta_mono.measurable.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ theta p from measureReal_nonneg)]
      exact measureReal_le_one)

private theorem pow_sub_pow_le_mul {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) (k : ℕ) :
    x ^ k - y ^ k ≤ k * (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : x ^ k - y ^ k ≥ 0 := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx k)
    have hyk : y ^ k ≤ 1 := pow_le_one₀ hy (hyx.trans hx)
    have e : x ^ (k+1) - y ^ (k+1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [e]
    push_cast
    have h1 : x * (x ^ k - y ^ k) ≤ x ^ k - y ^ k := by
      have := mul_le_mul_of_nonneg_right hx hxk
      linarith
    have h2 : (x - y) * y ^ k ≤ x - y := by
      have := mul_le_mul_of_nonneg_left hyk (sub_nonneg.mpr hyx)
      linarith
    linarith

/-- Explicit inner error. The gap between the extinction moment and the finite factorial
sum is at most k times the gap between two integrals, one of them an explicit rational. -/
theorem extinction_moment_le_moment_add (k n : ℕ) :
    (∫ p : unitInterval, (1 - theta p) ^ k) ≤
      (moment k n : ℝ) + k * ((tailMoment n : ℝ) - ∫ p : unitInterval, theta p) := by
  have B : Integrable (fun p : unitInterval ↦ (k : ℝ) * (clusterTail n p - theta p)) :=
    ((clusterTail_integrable n).sub theta_integrable).const_mul _
  have e : (moment k n : ℝ) + k * ((tailMoment n : ℝ) - ∫ p : unitInterval, theta p) =
      ∫ p : unitInterval, (stoppedProbability n p ^ k + k * (clusterTail n p - theta p)) := by
    rw [integral_add (stopped_integrable_aux n k) B, integral_const_mul,
      integral_sub (clusterTail_integrable n) theta_integrable, moment_eq_integral,
      tailMoment_eq_integral]
  rw [e]
  refine integral_mono (extinction_integrable k) ((stopped_integrable_aux n k).add B) fun p ↦ ?_
  obtain ⟨h0, h1⟩ := stoppedProbability_mem n p
  have hle := stoppedProbability_le_extinction n p
  have hd := pow_sub_pow_le_mul h0 hle (extinction_mem p).2 k
  have ht := not_stopped_le_clusterTail n p
  have hk : (k : ℝ) * ((1 - theta p) - stoppedProbability n p) ≤
      k * (clusterTail n p - theta p) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  linarith

/-- The finite certificate `p_c ≤ M_{k,n} + k ∫_{p<U} T_n(p) dp`, which holds for every
`U ≥ p_c`, can never improve on `U`: its right side is always at least `U`. -/
theorem moment_tail_certificate_vacuous (k n : ℕ) (U : unitInterval) :
    (U : ℝ) ≤ (moment k n : ℝ) + k * ∫ p : unitInterval, (Iio U).indicator (clusterTail n) p := by
  rw [moment_eq_integral, ← integral_const_mul,
    ← integral_add (stopped_integrable_aux n k)
      (((clusterTail_integrable n).indicator measurableSet_Iio).const_mul (k : ℝ))]
  have hI := (integrable_const (μ := (volume : Measure unitInterval)) (1 : ℝ)).indicator
    (s := Iio U) measurableSet_Iio
  have h := integral_mono hI ((stopped_integrable_aux n k).add
      (((clusterTail_integrable n).indicator measurableSet_Iio).const_mul (k : ℝ))) (fun p ↦ by
    have h0 := pow_nonneg (stoppedProbability_mem n p).1 k
    simp only [Pi.add_apply]
    by_cases hp : p ∈ Iio U
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      linarith [stopped_pow_lower_aux k n p]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
      simpa using h0)
  simpa [integral_indicator_const, measurableSet_Iio, measureReal_def,
    ENNReal.toReal_ofReal U.2.1] using h

theorem theta_le_clusterTail (n : ℕ) (p : unitInterval) : theta p ≤ clusterTail n p := by
  rw [clusterTail_eq_measure, theta, ← clusterSize_inter]
  exact measureReal_mono (iInter_subset _ n)

/-- The explicit rationals `tailMoment n` decrease to the integrated percolation density, so
the inner error bound tends to zero for each fixed k. -/
theorem tailMoment_tendsto :
    Tendsto (fun n ↦ (tailMoment n : ℝ)) atTop (𝓝 (∫ p : unitInterval, theta p)) := by
  simp_rw [tailMoment_eq_integral]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
  · exact fun n ↦ (clusterTail_continuous n).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro p
    rw [clusterTail_eq_measure, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · exact ae_of_all _ tendsto_clusterTail

theorem integral_theta_le_tailMoment (n : ℕ) :
    (∫ p : unitInterval, theta p) ≤ tailMoment n := by
  rw [tailMoment_eq_integral]
  exact integral_mono theta_integrable (clusterTail_integrable n) (theta_le_clusterTail n)

end SquareSite
