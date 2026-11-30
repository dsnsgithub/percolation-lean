module

public import SquareSite.Layers
public import SquareSite.Transports
public import SquareSite.Diagonal
public import SquareSite.Diamond
public import SquareSite.ExitBounds
public import SquareSite.OrderOfLimits
public import SquareSite.Comparison
public import SquareSite.Retention
public import SquareSite.Enclosures

public section

open Set Filter
open scoped Topology

namespace SquareSite

theorem threshold_moments_converge : ∃ f : ℕ → ℝ,
    (∀ k, Tendsto (fun n ↦ (moment k n : ℝ)) atTop (𝓝 (f k))) ∧
    Tendsto f atTop (𝓝 (criticalProbability : ℝ)) := moment_limits

theorem threshold_factorial_formula : (criticalProbability : ℝ) =
    limUnder atTop (fun k ↦ limUnder atTop (fun n ↦ (moment k n : ℝ))) := critical_eq_moment_limit

theorem fixed_depth_moments (n : ℕ) :
    Tendsto (fun k ↦ (moment k n : ℝ)) atTop (𝓝 0) := fixed_depth_limit n

theorem first_moment_example : moment 1 0 = 8/15 := by decide +kernel

theorem finite_cluster_tail (n : ℕ) (p : unitInterval) :
    clusterTail n p = marks.real (clusterSizeEvent p n) := clusterTail_eq_measure n p

theorem finite_moment_bounds (k n : ℕ) (s t : unitInterval) :
    (s : ℝ) * (1 - k * clusterTail n s) ≤ (moment k n : ℝ) ∧
    (moment k n : ℝ) ≤ (t : ℝ) + (1 - t : ℝ) * (1 - theta t)^k := moment_bounds k n s t

theorem diagonal_with_tail_estimate
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (moment n n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := diagonal_limit_of_subcritical_tail hsub

theorem finite_domain_lower_test (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (h : exitCost d (p : ℝ) < 1) : theta p = 0 ∧ p ≤ criticalProbability := finite_exit_criterion d hd p h

theorem radius_two_exit_polynomial (p : unitInterval) :
    exitCost (ball 2) (p : ℝ) = 28*(p : ℝ)^3 - 16*(p : ℝ)^4 := diamond_cost p

theorem radius_two_threshold_bound : ∃! a : ℝ,
    a ∈ Ioo (35518486/100000000 : ℝ) (35518487/100000000) ∧
    28*a^3 - 16*a^4 = 1 ∧ a ≤ (criticalProbability : ℝ) := diamond_root_bound

theorem critical_cluster_size (n : ℕ) :
    1 ≤ 4*(n+2 : ℝ)*clusterTail n criticalProbability := critical_tail_bound n

theorem threshold_from_finite_tests
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    criticalProbability = sSup {p : unitInterval | ∃ n, exitCost (ball n) (p : ℝ) < 1} := critical_eq_sup_exit_tests hsub

theorem rational_search_bounds : Monotone rationalLowerBound ∧
    ∀ n, (rationalLowerBound n : ℝ) ≤ (criticalProbability : ℝ) := ⟨rationalLowerBound_mono, rationalLowerBound_le⟩

theorem rational_search_exhaustive
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rationalLowerBound n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := rationalLowerBound_tendsto hsub

section Enclosures
open MeasureTheory

theorem moment_depth_monotone (k : ℕ) : Monotone (fun n ↦ moment k n) :=
  moment_mono_depth k

theorem moment_power_antitone (n : ℕ) : Antitone (fun k ↦ moment k n) :=
  moment_anti_power n

theorem moment_below_extinction_moment (k n : ℕ) :
    (moment k n : ℝ) ≤ ∫ p : unitInterval, (1 - theta p) ^ k :=
  moment_le_extinction_moment k n

theorem threshold_below_extinction_moment (k : ℕ) :
    (criticalProbability : ℝ) ≤ ∫ p : unitInterval, (1 - theta p) ^ k :=
  critical_le_extinction_moment k

theorem extinction_moments_decrease :
    Antitone (fun k : ℕ ↦ ∫ p : unitInterval, (1 - theta p) ^ k) :=
  extinction_moment_anti

theorem threshold_inf_sup :
    (criticalProbability : ℝ) = ⨅ k, ⨆ n, (moment k n : ℝ) :=
  critical_eq_iInf_iSup

theorem moment_uniform_upper_half {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, ∀ n, (moment k n : ℝ) < criticalProbability + ε :=
  moment_uniform_upper hε

theorem schedule_with_tail_estimate (κ : ℕ → ℕ) (hκ : Tendsto κ atTop atTop)
    (htail : ∀ p < criticalProbability,
      Tendsto (fun n : ℕ ↦ (κ n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (moment (κ n) n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) :=
  moment_schedule_limit κ hκ htail

theorem tail_moment_integral (n : ℕ) :
    (tailMoment n : ℝ) = ∫ p : unitInterval, clusterTail n p :=
  tailMoment_eq_integral n

theorem tail_moment_limit :
    Tendsto (fun n ↦ (tailMoment n : ℝ)) atTop (𝓝 (∫ p : unitInterval, theta p)) :=
  tailMoment_tendsto

theorem tail_moment_above_density (n : ℕ) :
    (∫ p : unitInterval, theta p) ≤ tailMoment n :=
  integral_theta_le_tailMoment n

theorem inner_error_bound (k n : ℕ) :
    (∫ p : unitInterval, (1 - theta p) ^ k) ≤
      (moment k n : ℝ) + k * ((tailMoment n : ℝ) - ∫ p : unitInterval, theta p) :=
  extinction_moment_le_moment_add k n

theorem tail_certificate_vacuous (k n : ℕ) (U : unitInterval) :
    (U : ℝ) ≤ (moment k n : ℝ) + k * ∫ p : unitInterval, (Iio U).indicator (clusterTail n) p :=
  moment_tail_certificate_vacuous k n U

end Enclosures

namespace Comparison

theorem bottleneck_polynomial (q : ℝ) : slack q = -polynomial q / 708 := slack_eq q

theorem bottleneck_root : ∃! a : ℝ, a ∈ Ioo (55921/100000 : ℝ) (55922/100000) ∧
    polynomial a = 0 ∧ slack a = 0 ∧ ∀ q ∈ Ioc a 1, slack q < 0 := sharp_row_endpoint

theorem edge_ceiling {q rW rS rC : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hW : rW ≤ 1) (hS : rS ≤ 1) (hC : rC ≤ 1)
    (hdom : (1+q)*q ≤ singleEdgeMass q rW rS rC) : 3*q^2 ≤ 1 := thinning_ceiling hq hW hS hC hdom

theorem revised_local_tests : Local.allTests (279613/500000) (45/83) := by decide +kernel

theorem fixed_rule_window :
    Local.allTests (55922789/100000000) (677777/1250000) ∧
    ∀ q h : ℚ, 0 ≤ h → h ≤ 1 → Local.allTests q h → q < 55922790/100000000 := Local.retention_window

theorem tuned_local_tests :
    let q : ℚ := 5592361/10000000
    let h : ℚ := 54253476/100000000
    Local.admissible q h Local.tunedSettings ∧ Local.normalized q h Local.tunedSettings ∧
    Local.allTests q h Local.tunedSettings := Local.tuned_rule_passes

theorem matching_graph_embedding : Function.Bijective layerCoordinates ∧
    (∀ a b, layerAdjacent a b → matchingAdjacent (layerCoordinates a) (layerCoordinates b)) ∧
    marks.map (fun (u : Ranks) v ↦ u (layerCoordinates v)) = layerMarks :=
  ⟨layer_embedding.1, layer_embedding.2, layer_product_law⟩

theorem matching_probability_bound (p : unitInterval) : layerTheta p ≤ matchingTheta p :=
  layer_le_matching p

theorem exploration_reduction (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1)
    (htransfer : 0 < theta q → 0 < layerTheta p) : q ≤ criticalProbability :=
  lower_of_layer_transfer q p hpq hdual htransfer

theorem tuned_batch_coupling (s : Local.Shape) (hs : s ∈ Local.shapes) (v : ℝ)
    (hl : (Local.inputFloor s.majority Local.tunedSettings : ℝ) ≤ v) (hu : v ≤ 1) :
    let q : ℚ := 5592361/10000000
    let h : ℚ := 54253476/100000000
    (∑ x ∈ s.masks, Local.independentMass q s x) = 1 ∧
    ∃ w, Local.MaskTransport s (fun x ↦ (Local.independentMass q s x : ℝ))
      (fun y ↦ Local.observedMass q h s v y Local.tunedSettings) w :=
  ⟨Local.tuned_product_normalized s hs, Local.tuned_monotone_transport s hs v hl hu⟩

end Comparison
end SquareSite
