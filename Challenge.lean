module

public import SquareSite.LayerModel
public import SquareSite.TransportModel
public import SquareSite.ExitModel
public import SquareSite.Model
public import SquareSite.ComparisonLaw
public import SquareSite.LocalTests
public import SquareSite.CouplingModel
public import SquareSite.HistoryModel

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

theorem square_in_matching (p : unitInterval) : theta p ≤ matchingTheta p :=
  by sorry

theorem harris_half_of_dual (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ)) :
    (1/2 : ℝ) ≤ (criticalProbability : ℝ) :=
  by sorry

theorem exploration_reduction_half (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (htransfer : 0 < theta q → 0 < layerTheta p) : q ≤ criticalProbability :=
  by sorry

theorem coupling_transfer {q p : unitInterval} (h : ComparisonCoupling q p) :
    0 < theta q → 0 < layerTheta p :=
  by sorry

theorem coupling_lower_bound (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : ComparisonCoupling q p) : q ≤ criticalProbability :=
  by sorry

theorem root_column_probability (p : unitInterval) :
    layerMarks.real (rootColumnOpen p) = (p : ℝ)^2 :=
  by sorry

theorem conditioned_coupling_lower_bound (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hp : 0 < (p : ℝ))
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : ConditionedCoupling q p) : q ≤ criticalProbability :=
  by sorry

end Comparison

namespace History

theorem adaptive_history_coupling {V : Type*} [DecidableEq V] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (e : Explore V) (R : Finset V) (he : WellFormed q e R) :
    (∀ g : Finset V → ℝ, joint q e R ∅ ∅ ∅ (fun _ _ X ↦ g X) =
      ∑ Z ∈ R.powerset, prodMass q R Z * g Z) ∧
    (∀ g : Finset V → Finset V → ℝ, joint q e R ∅ ∅ ∅ (fun Y D _ ↦ g Y D) =
      recordExpect e ∅ ∅ g) ∧
    (∀ f : Finset V → Finset V → Finset V → ℝ, (∀ Y D X, X ∩ D ⊆ Y → f Y D X = 0) →
      joint q e R ∅ ∅ ∅ f = 0) ∧
    (∀ f : Finset V → Finset V → Finset V → ℝ, (∀ Y D X, 0 ≤ f Y D X) →
      0 ≤ joint q e R ∅ ∅ ∅ f) ∧
    joint q e R ∅ ∅ ∅ (fun _ _ _ ↦ 1) = 1 :=
  by sorry

theorem local_transport_batch (q : ℚ) (s : Comparison.Local.Shape) (cols : Comparison.Local.Mask → ℝ)
    (w : Comparison.Local.Mask → Comparison.Local.Mask → ℝ)
    (hw : Comparison.Local.MaskTransport s (fun x ↦ (Comparison.Local.independentMass q s x : ℝ)) cols w) :
    (∀ ξ ∈ (Finset.range (s.majority + s.minority.toNat)).powerset,
      ∑ y ∈ (Finset.range (s.majority + s.minority.toNat)).powerset, w ξ y =
        prodMass (q : ℝ) (Finset.range (s.majority + s.minority.toNat)) ξ) ∧
    (∀ ξ y, w ξ y ≠ 0 → ξ ⊆ y) ∧ (∀ ξ y, 0 ≤ w ξ y) :=
  by sorry

end History
end SquareSite
