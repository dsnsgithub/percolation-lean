module

public import SquareSite.Layers
public import SquareSite.Transports
public import SquareSite.Diagonal
public import SquareSite.Diamond
public import SquareSite.ExitBounds
public import SquareSite.OrderOfLimits
public import SquareSite.Comparison
public import SquareSite.Retention
public import SquareSite.Coupling
public import SquareSite.HistoryBatch
public import SquareSite.HistoryRelabel
public import SquareSite.LayerCylinders
public import SquareSite.Exploration
public import SquareSite.LocalRule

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

theorem square_in_matching (p : unitInterval) : theta p ≤ matchingTheta p :=
  theta_le_matchingTheta p

theorem harris_half_of_dual (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ)) :
    (1/2 : ℝ) ≤ (criticalProbability : ℝ) :=
  half_le_critical_of_dual hdual

theorem exploration_reduction_half (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (htransfer : 0 < theta q → 0 < layerTheta p) : q ≤ criticalProbability :=
  lower_of_layer_transfer_half q p hpq hdual htransfer

theorem coupling_transfer {q p : unitInterval} (h : ComparisonCoupling q p) :
    0 < theta q → 0 < layerTheta p :=
  transfer_of_coupling h

theorem coupling_lower_bound (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : ComparisonCoupling q p) : q ≤ criticalProbability :=
  lower_of_coupling q p hpq hdual h

theorem root_column_probability (p : unitInterval) :
    layerMarks.real (rootColumnOpen p) = (p : ℝ)^2 :=
  rootColumn_measureReal p

theorem conditioned_coupling_lower_bound (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hp : 0 < (p : ℝ))
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : ConditionedCoupling q p) : q ≤ criticalProbability :=
  lower_of_conditioned_coupling q p hpq hp hdual h

theorem finite_coupling_transfer {q p : unitInterval} (h : FiniteComparisonCouplings q p) :
    0 < theta q → 0 < layerTheta p :=
  transfer_of_finite_couplings h

theorem finite_conditioned_lower_bound (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hp : 0 < (p : ℝ))
    (hdual : 1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ))
    (h : FiniteConditionedCouplings q p) : q ≤ criticalProbability :=
  lower_of_finite_conditioned q p hpq hp hdual h

theorem layer_cluster_limit (p : unitInterval) :
    (∀ n, MeasurableSet (layerClusterEvent p n)) ∧
    ⋂ n, layerClusterEvent p n = graphPercolates layerAdjacent ((0,0),0) p :=
  ⟨layerClusterEvent_measurable p, layerCluster_inter p⟩

namespace Local

theorem hidden_rule_tuned : ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent),
    ∀ o ∈ ({true, false} : Finset Bool), ∀ y ∈ s.masks,
      hiddenMass (5592361/10000000) (54253476/100000000) tunedSettings s a o y =
        maskMass (5592361/10000000) (54253476/100000000) s y a tunedSettings :=
  tuned_hidden_rule

theorem hidden_rule_revised : ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent),
    ∀ o ∈ ({true, false} : Finset Bool), ∀ y ∈ s.masks,
      hiddenMass (279613/500000) (45/83) {} s a o y = maskMass (279613/500000) (45/83) s y a {} :=
  revised_hidden_rule

end Local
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
  history_coupling h0 h1 e R he

theorem local_transport_batch (q : ℚ) (s : Comparison.Local.Shape) (cols : Comparison.Local.Mask → ℝ)
    (w : Comparison.Local.Mask → Comparison.Local.Mask → ℝ)
    (hw : Comparison.Local.MaskTransport s (fun x ↦ (Comparison.Local.independentMass q s x : ℝ)) cols w) :
    (∀ ξ ∈ (Finset.range (s.majority + s.minority.toNat)).powerset,
      ∑ y ∈ (Finset.range (s.majority + s.minority.toNat)).powerset, w ξ y =
        prodMass (q : ℝ) (Finset.range (s.majority + s.minority.toNat)) ξ) ∧
    (∀ ξ y, w ξ y ≠ 0 → ξ ⊆ y) ∧ (∀ ξ y, 0 ≤ w ξ y) :=
  batch_table_of_transport q s cols w hw

theorem relabelled_transport_table {V : Type*} [DecidableEq V] {φ : ℕ → V} (q : ℚ) (s : Comparison.Local.Shape)
    (cols : Comparison.Local.Mask → ℝ) (w : Comparison.Local.Mask → Comparison.Local.Mask → ℝ)
    (hw : Comparison.Local.MaskTransport s
      (fun x ↦ (Comparison.Local.independentMass q s x : ℝ)) cols w)
    (hφ : Set.InjOn φ (Finset.range (s.majority + s.minority.toNat))) :
    let B := (Finset.range (s.majority + s.minority.toNat)).image φ
    (∀ ξ ∈ B.powerset, ∑ y ∈ B.powerset,
        relabel φ (s.majority + s.minority.toNat) w ξ y = prodMass (q : ℝ) B ξ) ∧
    (∀ ξ y, relabel φ (s.majority + s.minority.toNat) w ξ y ≠ 0 → ξ ⊆ y) ∧
    (∀ ξ y, 0 ≤ relabel φ (s.majority + s.minority.toNat) w ξ y) :=
  site_table_of_transport q s cols w hw hφ

end History

namespace Exploration

theorem exploration_invariant (y : Finset ℕ) (records : List (Finset ℕ)) :
    Inv (run (rootState y) records) :=
  inv_run (inv_root y) records

theorem exploration_minority_slot {s : State} (hs : Inv s) {e : Entry} {rest : List Entry}
    (hst : s.stack = e :: rest) :
    (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≤ 1 :=
  minority_le_one hs hst

theorem exploration_missing_neighbour {s : State} (hs : Inv s) {e : Entry} {rest : List Entry}
    (hst : s.stack = e :: rest) {dx : Site} (hdx : e.parentDir = some dx)
    (horient : positive e.dir ≠ positive dx) :
    (freeDirs s.assigned e.pos (majorityDirs e.dir)).length ≤ 1 :=
  missing_neighbour hs hst hdx horient

theorem exploration_two_majority {s : State} (hs : Inv s) {e : Entry} {rest : List Entry}
    (hst : s.stack = e :: rest)
    (h2 : 2 ≤ (freeDirs s.assigned e.pos (majorityDirs e.dir)).length) :
    e.parentDir = none ∨ ∃ dx, e.parentDir = some dx ∧ positive e.dir = positive dx :=
  two_majority_slots hs hst h2

end Exploration
end SquareSite
