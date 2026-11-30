module

public import SquareSite.SeriesModel
public import SquareSite.Susceptibility
public import SquareSite.Diagonal
import Mathlib.Tactic.FieldSimp

/-! The supercritical density estimate gives an explicit upper bound on the
overshoot of every finite factorial sum. Correcting for it yields an exact series
for the critical probability with nonnegative rational terms. -/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SquareSite

private theorem power_integral {c : ℝ} (hc : c < 1) (k : ℕ) :
    (∫ x in c..1, ((1-x)/(1-c))^k) = (1-c)/(k+1) := by
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x^k) 1, sub_self, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
  field_simp [(sub_pos.mpr hc).ne']

/-- A finite error in one direction, uniform over the exploration depth n. -/
theorem moment_overshoot (k n : ℕ) :
    (moment k n : ℝ) ≤ (criticalProbability : ℝ) + (1-(criticalProbability : ℝ))/(k+1) := by
  let c : ℝ := criticalProbability
  let F := fun t : ℝ ↦ (∑ a ∈ stoppedMasks n, t^a.card*(1-t)^((ball (n+1)) \ a).card)^k
  have cont : Continuous F := by dsimp [F]; fun_prop
  have he (x : unitInterval) : F x = (stoppedProbability n x)^k := rfl
  rw [moment_eq_integral]
  change (∫ x : unitInterval, F (x : ℝ)) ≤ c+(1-c)/(k+1)
  rw [integral_subtype measurableSet_Icc F, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 c) (cont.intervalIntegrable c 1)]
  apply add_le_add
  · calc
      _ ≤ ∫ _x in (0:ℝ)..c, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on criticalProbability.2.1 (cont.intervalIntegrable ..) intervalIntegrable_const
        intro x hx
        let t : unitInterval := ⟨x, hx.1, hx.2.trans criticalProbability.2.2⟩
        exact pow_le_one₀ (stoppedProbability_mem n t).1 (stoppedProbability_mem n t).2
      _ = c := by simp
  · rcases lt_or_eq_of_le criticalProbability.2.2 with hc | hc
    · have pos : 0 < 1-c := sub_pos.mpr hc
      rw [← power_integral hc k]
      apply intervalIntegral.integral_mono_on criticalProbability.2.2 (cont.intervalIntegrable ..)
        (Continuous.intervalIntegrable (by fun_prop) ..)
      intro x hx
      let t : unitInterval := ⟨x, criticalProbability.2.1.trans hx.1, hx.2⟩
      rw [show F x = stoppedProbability n t ^ k from he t]
      apply pow_le_pow_left₀ (stoppedProbability_mem _ _).1
      apply (stoppedProbability_le_extinction n t).trans
      apply (le_div_iff₀ pos).mpr
      have hm := theta_mean_field t hx.1
      change x - c ≤ (1-c)*theta t at hm
      linarith only [hm]
    · change c = 1 at hc
      simp [hc]

theorem factorialLowerBound_mono : Monotone factorialLowerBound :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

theorem factorialLowerBound_le (n : ℕ) :
    (factorialLowerBound n : ℝ) ≤ (criticalProbability : ℝ) := by
  induction n with
  | zero => simpa [factorialLowerBound] using criticalProbability.2.1
  | succ n ih =>
    simp only [factorialLowerBound, Rat.cast_max, Rat.cast_sub, Rat.cast_div,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    apply max_le ih
    let m : ℝ := moment (n+1) (n+1)
    let c : ℝ := criticalProbability
    let k : ℝ := (n : ℝ)+1
    have pos : 0 < k := by dsimp [k]; positivity
    have hb := moment_overshoot (n+1) (n+1)
    have h : m - c ≤ (1-c)/(k+1) := by
      change m ≤ c + (1-c)/((↑(n+1 : ℕ) : ℝ)+1) at hb
      push_cast at hb
      linarith only [hb]
    have scaled := (le_div_iff₀ (by linarith : 0 < k+1)).mp h
    have corr : m-c ≤ (1-m)/k := (le_div_iff₀ pos).mpr (by linarith only [scaled])
    change m-(1-m)/k ≤ c
    linarith only [corr]

theorem factorialLowerBound_limit :
    Tendsto (fun n ↦ (factorialLowerBound n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := by
  let m := fun n : ℕ ↦ (moment (n+1) (n+1) : ℝ)
  have hm : Tendsto m atTop (𝓝 (criticalProbability : ℝ)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (diagonal_limit_of_subcritical_tail subcritical_scaled_tail)
  have inv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc : Tendsto (fun n ↦ m n - (1-m n)/((n:ℝ)+1)) atTop (𝓝 (criticalProbability : ℝ)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero, sub_zero] using
      hm.sub ((tendsto_const_nhds.sub hm).mul inv)
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hc tendsto_const_nhds _ (fun n ↦ factorialLowerBound_le (n+1))
  intro n
  have low := le_max_right (factorialLowerBound n)
    (moment (n+1) (n+1) - (1-moment (n+1) (n+1))/(n+1:ℚ))
  dsimp only [m]
  rw [factorialLowerBound]
  exact_mod_cast low

/-- Explicit nonnegative rational terms with sum p_c. -/
theorem factorial_series :
    (∀ n : ℕ, 0 ≤ factorialLowerBound (n+1) - factorialLowerBound n) ∧
    HasSum (fun n ↦ ((factorialLowerBound (n+1) - factorialLowerBound n : ℚ) : ℝ))
      (criticalProbability : ℝ) := by
  have pos (n : ℕ) : 0 ≤ factorialLowerBound (n+1) - factorialLowerBound n :=
    sub_nonneg.mpr (factorialLowerBound_mono (Nat.le_succ n))
  refine ⟨pos, (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by exact_mod_cast pos n) _).mpr ?_⟩
  have partialSum (n : ℕ) : (∑ i ∈ Finset.range n,
      ((factorialLowerBound (i+1) - factorialLowerBound i : ℚ) : ℝ)) = (factorialLowerBound n : ℝ) := by
    induction n with
    | zero => simp [factorialLowerBound]
    | succ n ih => rw [Finset.sum_range_succ, ih, Rat.cast_sub]; ring
  simpa only [partialSum] using factorialLowerBound_limit

end SquareSite
