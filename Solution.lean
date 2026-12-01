module

public import Statements

public import SquareSite.MatchingBlock
public import SquareSite.MomentSeries
public import SquareSite.Layers
public import SquareSite.Transports
public import SquareSite.Diagonal
public import SquareSite.Diamond
public import SquareSite.ExitBounds
public import SquareSite.OrderOfLimits
public import SquareSite.Comparison
public import SquareSite.Retention
public import SquareSite.Susceptibility
public import SquareSite.Duality.SubcriticalCrossing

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

theorem finite_witness_iff_subcritical (p : unitInterval) :
    p < criticalProbability ↔ ∃ d : Finset Site, (0,0) ∈ d ∧ exitCost d (p : ℝ) < 1 :=
  subcritical_iff_exit p

theorem supercritical_density_bound (p : unitInterval) (hp : criticalProbability ≤ p) :
    (p : ℝ) - criticalProbability ≤ (1-(criticalProbability : ℝ)) * theta p :=
  theta_mean_field p hp

theorem finite_tail_density_lower_bound (n : ℕ) (p : unitInterval) :
    (p : ℝ) - clusterTail n p ≤ (criticalProbability : ℝ) :=
  density_sub_tail_le n p

theorem truncated_susceptibility_bound (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (h : exitCost d (p : ℝ) < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, clusterTail j p ≤ d.card / (1-exitCost d (p : ℝ)) :=
  susceptibility_bound d hd p h n

theorem subcritical_tail_decay (p : unitInterval) (hp : p < criticalProbability) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)*clusterTail n p) atTop (𝓝 0) :=
  subcritical_scaled_tail p hp

theorem rational_search_converges :
    Tendsto (fun n ↦ (rationalLowerBound n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) :=
  rationalLowerBound_tendsto subcritical_scaled_tail

theorem critical_from_diamonds :
    criticalProbability = sSup {p : unitInterval | ∃ n, exitCost (ball n) (p : ℝ) < 1} :=
  critical_eq_sup_exit_tests subcritical_scaled_tail

theorem factorial_diagonal_converges :
    Tendsto (fun n ↦ (moment n n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) :=
  diagonal_limit_of_subcritical_tail subcritical_scaled_tail

theorem factorial_excess_bound (k n : ℕ) :
    (moment k n : ℝ) ≤ (criticalProbability : ℝ) + (1-(criticalProbability : ℝ))/(k+1) :=
  moment_overshoot k n

theorem corrected_factorial_bounds : Monotone factorialLowerBound ∧
    (∀ n, (factorialLowerBound n : ℝ) ≤ (criticalProbability : ℝ)) ∧
    Tendsto (fun n ↦ (factorialLowerBound n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) :=
  ⟨factorialLowerBound_mono, factorialLowerBound_le, factorialLowerBound_limit⟩

theorem exact_positive_factorial_series :
    (∀ n : ℕ, 0 ≤ factorialLowerBound (n+1) - factorialLowerBound n) ∧
    HasSum (fun n ↦ ((factorialLowerBound (n+1) - factorialLowerBound n : ℚ) : ℝ))
      (criticalProbability : ℝ) :=
  factorial_series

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

theorem matching_block_algebraic_bound : ∃! a : ℝ,
    a ∈ Ioo (18768920/100000000 : ℝ) (18768921/100000000) ∧
    32*a^2-20*a^3+4*a^4 = 1 ∧ a ≤ (matchingCritical : ℝ) ∧
    (criticalProbability : ℝ) ≤ 1-a := threshold_upper_block_root

theorem matching_block_upper_bound : (criticalProbability : ℝ) < 8123108/10000000 := threshold_upper_block

end Comparison
namespace Duality

open Comparison in
theorem matching_subcritical_tail (q : unitInterval) (hq : q < matchingCritical) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)*marks.real (matchingSizeEvent q n)) atTop (𝓝 0) :=
  matching_scaled_tail q hq

open Comparison in
theorem matching_crossing_finite_bound (q : unitInterval) (n : ℕ) :
    starCrossProb q n ≤ (n+1 : ℝ)*marks.real (matchingSizeEvent q n) :=
  star_crossing_size_bound q n

open Comparison in
theorem matching_subcritical_crossings (q : unitInterval) (hq : q < matchingCritical) :
    Tendsto (starCrossProb q) atTop (𝓝 0) :=
  subcritical_star_crossing q hq

open Comparison in
theorem dual_upper_half : (criticalProbability : ℝ) + (matchingCritical : ℝ) ≤ 1 :=
  critical_sum_upper

open Comparison in
theorem matching_theta_dominates (p : unitInterval) : theta p ≤ matchingTheta p :=
    theta_le_matchingTheta p

open Comparison in
theorem matching_critical_le_critical : matchingCritical ≤ criticalProbability :=
    matchingCritical_le_criticalProbability

theorem board_crossing_dichotomy (c : Site → Bool) (m n : ℕ) :
    openCrossingLR c m n ∨ closedStarCrossingBT c m n :=
    crossing_dichotomy c m n

theorem board_crossing_exclusion (c : Site → Bool) (m n : ℕ) :
    ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n) :=
    crossing_exclusion c m n

theorem square_crossing_duality (p : unitInterval) (n : ℕ) :
    crossProb p n + starCrossProb (unitInterval.symm p) n = 1 :=
    crossProb_add_starCrossProb p n

open Comparison in
theorem dual_lower_half_of_crossing
    (hcross : ∀ p : unitInterval, criticalProbability < p → Tendsto (crossProb p) atTop (𝓝 1))
    (hstar : ∀ q : unitInterval, matchingCritical < q → Tendsto (starCrossProb q) atTop (𝓝 1)) :
    1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ) :=
    one_le_critical_add_matching hcross hstar

open Comparison in
theorem dual_upper_half_of_crossing
    (hcross : ∀ p : unitInterval, p < criticalProbability → Tendsto (crossProb p) atTop (𝓝 0))
    (hstar : ∀ q : unitInterval, q < matchingCritical → Tendsto (starCrossProb q) atTop (𝓝 0)) :
    (criticalProbability : ℝ) + (matchingCritical : ℝ) ≤ 1 :=
    critical_add_matching_le_one hcross hstar

open Comparison in
theorem dual_of_crossing_estimates
    (hsup : ∀ p : unitInterval, criticalProbability < p → Tendsto (crossProb p) atTop (𝓝 1))
    (hsub : ∀ p : unitInterval, p < criticalProbability → Tendsto (crossProb p) atTop (𝓝 0))
    (hsup' : ∀ q : unitInterval, matchingCritical < q → Tendsto (starCrossProb q) atTop (𝓝 1))
    (hsub' : ∀ q : unitInterval, q < matchingCritical → Tendsto (starCrossProb q) atTop (𝓝 0)) :
    (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1 :=
    critical_duality_of_crossing_estimates hsup hsub hsup' hsub'

theorem square_crossing_union_bound (p : unitInterval) (n : ℕ) :
    crossProb p n ≤ (n + 1) * clusterTail n p :=
    crossProb_le_tail p n

open Comparison in
theorem dual_upper_half_of_tail
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0))
    (hstar : ∀ q : unitInterval, q < matchingCritical → Tendsto (starCrossProb q) atTop (𝓝 0)) :
    (criticalProbability : ℝ) + (matchingCritical : ℝ) ≤ 1 :=
    critical_add_matching_le_one_of_tail hsub hstar

end Duality
end SquareSite
