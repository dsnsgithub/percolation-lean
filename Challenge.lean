module

public import SquareSite.LayerModel
public import SquareSite.TransportModel
public import SquareSite.ExitModel
public import SquareSite.Model
public import SquareSite.ComparisonLaw
public import SquareSite.LocalTests
public import SquareSite.EnclosureModel

/-! Independent specifications for Lean Comparator. The placeholders live only in the
challenge module. Solution imports the model and proved lemmas independently. -/

public section

open Set Filter
open scoped Topology

namespace SquareSite

theorem threshold_moments_converge : ∃ f : ℕ → ℝ,
    (∀ k, Tendsto (fun n ↦ (moment k n : ℝ)) atTop (𝓝 (f k))) ∧
    Tendsto f atTop (𝓝 (criticalProbability : ℝ)) := by sorry

theorem threshold_factorial_formula : (criticalProbability : ℝ) =
    limUnder atTop (fun k ↦ limUnder atTop (fun n ↦ (moment k n : ℝ))) := by sorry

theorem fixed_depth_moments (n : ℕ) :
    Tendsto (fun k ↦ (moment k n : ℝ)) atTop (𝓝 0) := by sorry

theorem first_moment_example : moment 1 0 = 8/15 := by sorry

theorem finite_cluster_tail (n : ℕ) (p : unitInterval) :
    clusterTail n p = marks.real (clusterSizeEvent p n) := by sorry

theorem finite_moment_bounds (k n : ℕ) (s t : unitInterval) :
    (s : ℝ) * (1 - k * clusterTail n s) ≤ (moment k n : ℝ) ∧
    (moment k n : ℝ) ≤ (t : ℝ) + (1 - t : ℝ) * (1 - theta t)^k := by sorry

theorem diagonal_with_tail_estimate
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (moment n n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := by sorry

theorem finite_domain_lower_test (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (h : exitCost d (p : ℝ) < 1) : theta p = 0 ∧ p ≤ criticalProbability := by sorry

theorem radius_two_exit_polynomial (p : unitInterval) :
    exitCost (ball 2) (p : ℝ) = 28*(p : ℝ)^3 - 16*(p : ℝ)^4 := by sorry

theorem radius_two_threshold_bound : ∃! a : ℝ,
    a ∈ Ioo (35518486/100000000 : ℝ) (35518487/100000000) ∧
    28*a^3 - 16*a^4 = 1 ∧ a ≤ (criticalProbability : ℝ) := by sorry

theorem critical_cluster_size (n : ℕ) :
    1 ≤ 4*(n+2 : ℝ)*clusterTail n criticalProbability := by sorry

theorem threshold_from_finite_tests
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    criticalProbability = sSup {p : unitInterval | ∃ n, exitCost (ball n) (p : ℝ) < 1} := by sorry

theorem rational_search_bounds : Monotone rationalLowerBound ∧
    ∀ n, (rationalLowerBound n : ℝ) ≤ (criticalProbability : ℝ) := by sorry

theorem rational_search_exhaustive
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rationalLowerBound n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := by sorry

section Enclosures
open MeasureTheory

theorem moment_depth_monotone (k : ℕ) : Monotone (fun n ↦ moment k n) := by sorry

theorem moment_power_antitone (n : ℕ) : Antitone (fun k ↦ moment k n) := by sorry

theorem moment_below_extinction_moment (k n : ℕ) :
    (moment k n : ℝ) ≤ ∫ p : unitInterval, (1 - theta p) ^ k := by sorry

theorem threshold_below_extinction_moment (k : ℕ) :
    (criticalProbability : ℝ) ≤ ∫ p : unitInterval, (1 - theta p) ^ k := by sorry

theorem extinction_moments_decrease :
    Antitone (fun k : ℕ ↦ ∫ p : unitInterval, (1 - theta p) ^ k) := by sorry

theorem threshold_inf_sup :
    (criticalProbability : ℝ) = ⨅ k, ⨆ n, (moment k n : ℝ) := by sorry

theorem moment_uniform_upper_half {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, ∀ n, (moment k n : ℝ) < criticalProbability + ε := by sorry

theorem schedule_with_tail_estimate (κ : ℕ → ℕ) (hκ : Tendsto κ atTop atTop)
    (htail : ∀ p < criticalProbability,
      Tendsto (fun n : ℕ ↦ (κ n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (moment (κ n) n : ℝ)) atTop (𝓝 (criticalProbability : ℝ)) := by sorry

theorem tail_moment_integral (n : ℕ) :
    (tailMoment n : ℝ) = ∫ p : unitInterval, clusterTail n p := by sorry

theorem tail_moment_limit :
    Tendsto (fun n ↦ (tailMoment n : ℝ)) atTop (𝓝 (∫ p : unitInterval, theta p)) := by sorry

theorem tail_moment_above_density (n : ℕ) :
    (∫ p : unitInterval, theta p) ≤ tailMoment n := by sorry

theorem inner_error_bound (k n : ℕ) :
    (∫ p : unitInterval, (1 - theta p) ^ k) ≤
      (moment k n : ℝ) + k * ((tailMoment n : ℝ) - ∫ p : unitInterval, theta p) := by sorry

theorem tail_certificate_vacuous (k n : ℕ) (U : unitInterval) :
    (U : ℝ) ≤ (moment k n : ℝ) + k * ∫ p : unitInterval, (Iio U).indicator (clusterTail n) p := by sorry

end Enclosures

namespace Comparison

theorem bottleneck_polynomial (q : ℝ) : slack q = -polynomial q / 708 := by sorry

theorem bottleneck_root : ∃! a : ℝ, a ∈ Ioo (55921/100000 : ℝ) (55922/100000) ∧
    polynomial a = 0 ∧ slack a = 0 ∧ ∀ q ∈ Ioc a 1, slack q < 0 := by sorry

theorem edge_ceiling {q rW rS rC : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hW : rW ≤ 1) (hS : rS ≤ 1) (hC : rC ≤ 1)
    (hdom : (1+q)*q ≤ singleEdgeMass q rW rS rC) : 3*q^2 ≤ 1 := by sorry

theorem revised_local_tests : Local.allTests (279613/500000) (45/83) := by sorry

theorem fixed_rule_window :
    Local.allTests (55922789/100000000) (677777/1250000) ∧
    ∀ q h : ℚ, 0 ≤ h → h ≤ 1 → Local.allTests q h → q < 55922790/100000000 := by sorry

theorem tuned_local_tests :
    let q : ℚ := 5592361/10000000
    let h : ℚ := 54253476/100000000
    Local.admissible q h Local.tunedSettings ∧ Local.normalized q h Local.tunedSettings ∧
    Local.allTests q h Local.tunedSettings := by sorry

theorem matching_graph_embedding : Function.Bijective layerCoordinates ∧
    (∀ a b, layerAdjacent a b → matchingAdjacent (layerCoordinates a) (layerCoordinates b)) ∧
    marks.map (fun (u : Ranks) v ↦ u (layerCoordinates v)) = layerMarks :=
  by sorry

theorem matching_probability_bound (p : unitInterval) : layerTheta p ≤ matchingTheta p :=
  by sorry

theorem exploration_reduction (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1)
    (htransfer : 0 < theta q → 0 < layerTheta p) : q ≤ criticalProbability :=
  by sorry

theorem tuned_batch_coupling (s : Local.Shape) (hs : s ∈ Local.shapes) (v : ℝ)
    (hl : (Local.inputFloor s.majority Local.tunedSettings : ℝ) ≤ v) (hu : v ≤ 1) :
    let q : ℚ := 5592361/10000000
    let h : ℚ := 54253476/100000000
    (∑ x ∈ s.masks, Local.independentMass q s x) = 1 ∧
    ∃ w, Local.MaskTransport s (fun x ↦ (Local.independentMass q s x : ℝ))
      (fun y ↦ Local.observedMass q h s v y Local.tunedSettings) w :=
  by sorry

end Comparison
end SquareSite
