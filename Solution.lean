module

public import SquareSite.Layers
public import SquareSite.Transports
public import SquareSite.Diagonal
public import SquareSite.Diamond
public import SquareSite.ExitBounds
public import SquareSite.OrderOfLimits
public import SquareSite.Comparison
public import SquareSite.Retention
public import SquareSite.Paper2611.LowerChecks
public import SquareSite.Paper2611.LowerTransport
public import SquareSite.Paper2611.LowerSteps
public import SquareSite.Paper2611.MatchingImage
public import SquareSite.Paper2611.UpperTilings
public import SquareSite.Paper2611.Reductions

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
namespace Paper2611

open SquareSite.Comparison SquareSite.Comparison.Local

theorem lemma23_scalar_inequalities : scalarCertificate q₀ d₀ γ₀ T₀ Z₀ M₀ N₀ := scalar_certificate

theorem lemma23_input_floor : min M₀ (γ₀*N₀) = 3453453/12500000 ∧
    F q₀ (a q₀ γ₀ * Z₀) (Bstar q₀ d₀) =
      575162746015891485151323/1402509817889376385151323 := ⟨input_floor_value, table_first_row⟩

theorem section23_comparisons : lowerCertificate q₀ d₀ γ₀ M₀ N₀ := lower_certificate

theorem section23_upper_event_counts :
    (⟨0,true⟩ : Shape).upperEvents.card = 1 ∧ (⟨1,false⟩ : Shape).upperEvents.card = 1 ∧
    (⟨1,true⟩ : Shape).upperEvents.card = 4 ∧ (⟨2,false⟩ : Shape).upperEvents.card = 4 ∧
    (⟨2,true⟩ : Shape).upperEvents.card = 18 := upper_event_counts

theorem section23_binding_margin : eitherMajority ∈ (⟨2,false⟩ : Shape).upperEvents ∧
    margin q₀ d₀ γ₀ M₀ ⟨2,false⟩ eitherMajority / (1 + q₀*M₀) =
      14394176127638528447/131099282080000000000000000 ∧
    (1-q₀)^2 - (q₀^3 + q₀^4*(q₀*M₀ + (1-q₀)))/(1+q₀*M₀) =
      14394176127638528447/131099282080000000000000000 ∧
    ∀ s ∈ shapes, ∀ U ∈ s.upperEvents, ∀ v ∈ ({inputLow γ₀ M₀ N₀ s.majority, 1} : Finset ℚ),
      (14394176127638528447/131099282080000000000000000 : ℚ) ≤ margin q₀ d₀ γ₀ v s U / (1 + q₀*v) :=
  ⟨binding_margin.1, binding_margin.2.1, binding_margin.2.2, binding_margin_minimal⟩

theorem lemma24_batch_coupling (s : Shape) (hs : s ∈ shapes) (v : ℝ)
    (hl : (inputLow γ₀ M₀ N₀ s.majority : ℝ) ≤ v) (hu : v ≤ 1) :
    (∑ x ∈ s.masks, independentMass q₀ s x) = 1 ∧
    ∃ w, MaskTransport s (fun x ↦ (independentMass q₀ s x : ℝ)) (fun y ↦ observedMass s v y) w :=
  ⟨product_normalized s hs, batch_coupling s hs v hl hu⟩

theorem lemma23_branch_step {A r₁ r₂ h W : ℝ} (hA : 1 ≤ A) (h₁ : (T₀ : ℝ) ≤ r₁)
    (h₂ : (T₀ : ℝ) ≤ r₂) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hW0 : 0 ≤ W) (hWB : W ≤ (B q₀ : ℝ)) :
    (T₀ : ℝ) ≤ Fr (q₀ : ℝ) (A*(r₁*r₂)) (h*W) ∧ Fr (q₀ : ℝ) (A*(r₁*r₂)) (h*W) ≤ 1 := branch_ratio_step hA h₁ h₂ hh0 hh1 hW0 hWB

theorem lemma23_type_change {AV hz : ℝ} (hAV : (T₀ : ℝ)^2 ≤ AV) (hz0 : 0 ≤ hz) (hz1 : hz ≤ 1) :
    (Z₀ : ℝ) ≤ (N₀ : ℝ) ∧ (N₀ : ℝ) ≤ Fr (q₀ : ℝ) AV hz := type_change_message hAV hz0 hz1

theorem lemma23_F_monotone {q X x Y y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hX : 0 ≤ X) (hXx : X ≤ x)
    (hy : 0 ≤ y) (hyY : y ≤ Y) : Fr q X Y ≤ Fr q x y := Fr_mono hq0 hq1 hX hXx hy hyY

theorem matching_image_exact (a b : LayerSite) :
    layerAdjacent a b ↔
      matchingAdjacent (layerCoordinates a) (layerCoordinates b) ∧
        ¬ omittedEdge (layerCoordinates a) (layerCoordinates b) := layer_image_iff a b

theorem upper_cross_tile_edges :
    (∀ u v : Site, tile 0 u ≠ tile 0 v → (adjJ u v ↔ adjH u v)) ∧
    (∀ u v : Site, tile 1 u ≠ tile 1 v → (adjH u v ↔ v ∈ neighbors u)) := ⟨crossTile_J_H, fun u v hc ↦ (crossTile_H_S u v hc).trans (nearest_iff u v)⟩

theorem upper_factors_are_tile_intersections (u v : Site) :
    factorKey u = factorKey v ↔ tile 0 u = tile 0 v ∧ tile 1 u = tile 1 v := factor_eq_iff u v

theorem theorem1_lower_conditional (q p : unitInterval) (hq : (q : ℝ) = 11171/20000)
    (hp : (p : ℝ) = 8829/20000)
    (hdual : (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1)
    (htransfer : 0 < theta q → 0 < layerTheta p) :
    (11171/20000 : ℝ) ≤ (criticalProbability : ℝ) := lower_bound_conditional q p hq hp hdual htransfer

theorem theorem1_upper_final_step (u : unitInterval) (h : 0 < theta u) :
    criticalProbability ≤ u := critical_le_of_theta_pos u h

end Paper2611

end SquareSite
