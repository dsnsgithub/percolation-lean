module

public import SquareSite.Layers
public import SquareSite.Transports
public import SquareSite.Diagonal
public import SquareSite.Diamond
public import SquareSite.ExitBounds
public import SquareSite.OrderOfLimits
public import SquareSite.Comparison
public import SquareSite.Retention
public import SquareSite.ExactValue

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

namespace ExactValue

theorem farey_gap {p₁ q₁ p₂ q₂ a b : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * q₁ - p₁ * q₂ = 1) (h₁ : p₁ * b < a * q₁) (h₂ : a * q₂ < p₂ * b) :
    q₁ + q₂ ≤ b := SquareSite.ExactValue.farey_denominator_gap hq₁ hq₂ hdet h₁ h₂

theorem rational_exclusion (a : ℤ) (b : ℕ) (hb0 : 0 < b) (hb : b < 245935) :
    ¬ ((592746050782 / 10 ^ 12 : ℝ) ≤ a / b ∧ (a / b : ℝ) ≤ 592746050794 / 10 ^ 12) :=
  SquareSite.ExactValue.no_small_rational a b hb0 hb

theorem quadratic_exclusion (c₀ c₁ c₂ : ℤ) (h₁ : |c₁| ≤ 100) (h₂ : |c₂| ≤ 100)
    (hne : ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)) (x : ℝ)
    (hx : x ∈ Icc (592746050782 / 10 ^ 12 : ℝ) (592746050794 / 10 ^ 12)) :
    (c₀ : ℝ) + c₁ * x + c₂ * x ^ 2 ≠ 0 := SquareSite.ExactValue.no_small_quadratic c₀ c₁ c₂ h₁ h₂ hne x hx

theorem critical_ne_triangular_bond :
    (criticalProbability : ℝ) ≠ 2 * Real.sin (Real.pi / 18) := SquareSite.ExactValue.critical_ne_two_sin_pi_div_18

theorem envelope_consequences
    (h : (criticalProbability : ℝ) ∈ Icc (592746050782 / 10 ^ 12 : ℝ) (592746050794 / 10 ^ 12)) :
    (∀ (a : ℤ) (b : ℕ), 0 < b → b < 245935 → (criticalProbability : ℝ) ≠ a / b) ∧
    (∀ c₀ c₁ c₂ : ℤ, |c₁| ≤ 100 → |c₂| ≤ 100 → ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) →
      (c₀ : ℝ) + c₁ * (criticalProbability : ℝ) + c₂ * (criticalProbability : ℝ) ^ 2 ≠ 0) :=
  SquareSite.ExactValue.envelope_implies h

theorem square_not_self_matching :
    ∃ a b : Site, Comparison.matchingAdjacent a b ∧ b ∉ neighbors a := SquareSite.ExactValue.matching_strictly_larger

end ExactValue

end SquareSite
