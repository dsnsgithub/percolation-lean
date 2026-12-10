import PercolationThreshold.Defs
import PercolationThreshold.LLN
import PercolationThreshold.CorrelationLength
import PercolationThreshold.Fluctuations
import PercolationThreshold.NonGaussian

/-!
# Formal Solution: Berlyand & Wehr (1997)

Complete, zero-`sorry`, standard-axiom proofs of all 16 challenge theorems from:
Leonid Berlyand and Jan Wehr,
"Non-Gaussian Limiting Behavior of the Percolation Threshold in a Large System",
*Communications in Mathematical Physics* 185, 73–92 (1997).

Verified against `Challenge.lean` via `lake comparator`.
-/

open scoped Topology
open Filter MeasureTheory Set PercolationThreshold

namespace BerlyandWehr1997

theorem theorem_1_3 (F : PercolationFamily) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L => probUnif (fun ω => δ < |pcL (F.Γ L) ω - F.pc|)) atTop (𝓝 0) :=
  PercolationThreshold.theorem_1_3 F δ hδ

theorem corollary_2_1 (F : PercolationFamily) :
    Tendsto (fun L => expUnif (pcL (F.Γ L))) atTop (𝓝 F.pc) ∧
    ∀ δ > 0, Tendsto (fun L =>
      probUnif (fun ω => δ < |pcL (F.Γ L) ω - expUnif (pcL (F.Γ L))|)) atTop (𝓝 0) :=
  PercolationThreshold.corollary_2_1 F

theorem proposition_1_1
    (d : ℕ) (hd : 1 ≤ d)
    (τ π : ℕ → ℝ → ℝ) (p : ℝ) (ζ_inv : ℝ) (_hζ : 0 < ζ_inv)
    (hτ_pos : ∀ L ≥ 1, 0 < τ L p)
    (hπ_pos : ∀ L ≥ 1, 0 < π L p)
    (hτ_lim : Tendsto (fun L : ℕ => Real.log (τ L p) / (L : ℝ)) atTop (𝓝 (-ζ_inv)))
    (hπ_upper : ∀ L ≥ 1, π L p ≤ ((L + 1 : ℕ) : ℝ) ^ (2 * d) * Real.sqrt (τ (2 * L) p))
    (hπ_lower : ∀ L ≥ 1, τ L p ^ 2 / (4 * (d : ℝ) ^ 2) ≤ π L p) :
    ζ_inv ≤ xiInv π p ∧ xiInv π p ≤ 2 * ζ_inv :=
  PercolationThreshold.proposition_1_1 d hd τ π p ζ_inv _hζ hτ_pos hπ_pos hτ_lim hπ_upper hπ_lower

theorem proposition_1_2_le (M : ScalingPercolationModel) (L : ℕ) (hL : 1 ≤ L) :
    M.L0_fn (pcMinus M.L0_fn M.pc L) ≤ L :=
  PercolationThreshold.proposition_1_2_le M L hL

theorem proposition_1_2_ratio (M : ScalingPercolationModel) :
    Tendsto (fun L : ℕ => (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ)) atTop (𝓝 1) :=
  PercolationThreshold.proposition_1_2_ratio M

theorem proposition_1_2_regvar (M : ScalingPercolationModel) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun L : ℕ => deltaMinus M.L0_fn M.pc (t * (L : ℝ)) / deltaMinus M.L0_fn M.pc L)
      atTop (𝓝 (t ^ (-1 / M.ν_minus))) :=
  PercolationThreshold.proposition_1_2_regvar M t ht

theorem proposition_A1_1
    (π π_rect : ℕ → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (L₀ L₁ : ℕ) (hL₀ : 1 ≤ L₀) (hL₁ : 1 ≤ L₁)
    (hπ_pos : ∀ L ≥ 1, 0 < π L)
    (hπ_le_rect : ∀ L ≥ 1, π L ≤ π_rect L)
    (hrect_anti : AntitoneOn π_rect (Set.Ici 1))
    (hrescale : ∀ L ≥ 1, π_rect L ≤ ε → π_rect (2 * L) ≤ π_rect L ^ 2)
    (hL₁_bound : π_rect L₁ ≤ ε)
    (A : ℝ) (hA : 0 < A) (hL₁_le : (L₁ : ℝ) ≤ A * (L₀ : ℝ))
    (B : ℝ) (hB : 0 < B)
    (hlower_ev : ∃ N₀ : ℕ, ∀ L ≥ N₀, Real.exp (-B * (L : ℝ) / (L₀ : ℝ)) ≤ π L) :
    ∃ k > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ (L : ℕ), 1 ≤ L → k * Real.exp (-c₁ * (L : ℝ) / (L₀ : ℝ)) ≤ π L) ∧
      (∀ (L : ℕ), L₁ ≤ L → π L ≤ Real.exp (-c₂ * (L : ℝ) / (L₀ : ℝ))) :=
  PercolationThreshold.proposition_A1_1 π π_rect ε hε0 hε1 L₀ L₁ hL₀ hL₁ hπ_pos hπ_le_rect
    hrect_anti hrescale hL₁_bound A hA hL₁_le B hB hlower_ev

theorem proposition_A2_1
    (S : ℝ → ℝ) (hS_pos : ∀ x > 0, 0 < S x)
    (hK : KaramataRep S)
    (hS_bdd : ∀ z₀ > 0, ∃ M > 0, ∀ z ≥ z₀, S z ≤ M)
    (c ν : ℝ) (hc : 0 < c) (hν : 0 < ν) (k : ℕ) :
    ∃ t₀ > 0, ∃ B > 0, ∀ t, 0 < t → t ≤ t₀ →
      ∫ z in Set.Ioi (0 : ℝ), z ^ k * Real.exp (-c * z ^ ν * (S t / S (z * t))) ≤ B :=
  PercolationThreshold.proposition_A2_1 S hS_pos hK hS_bdd c ν hc hν k

theorem proposition_3_1 (M : TwoDScalingModel) :
    ∃ c > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (delta0 M.L0_fn M.pc L) ^ 2 ≤
        expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) :=
  PercolationThreshold.proposition_3_1 M

theorem proposition_3_2 (M : TwoDScalingModel) :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) ≤ C * (delta0 M.L0_fn M.pc L) ^ 2 :=
  PercolationThreshold.proposition_3_2 M

theorem theorem_1_7 (M : TwoDScalingModel) :
    ∃ c > 0, ∃ C > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (delta0 M.L0_fn M.pc L) ^ 2 ≤ expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) ∧
      expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) ≤ C * (delta0 M.L0_fn M.pc L) ^ 2 :=
  PercolationThreshold.theorem_1_7 M

theorem proposition_4_1 (M : TwoDScalingModel) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℝ → ℝ,
      ConvergesInDist (fun k => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (φ k)) F :=
  PercolationThreshold.proposition_4_1 M

theorem proposition_4_2 (M : TwoDScalingModel) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (F : ℝ → ℝ)
    (hconv : ConvergesInDist (fun k => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (φ k)) F) :
    ¬ IsDegenerateCDF F :=
  PercolationThreshold.proposition_4_2 M φ hφ F hconv

theorem proposition_4_3 (M : TwoDScalingModel) (hν2 : M.ν_minus < 2)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : ℝ → ℝ)
    (hconv : ConvergesInDist (fun k => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (φ k)) F) :
    ¬ IsNonDegenerateGaussianCDF F :=
  PercolationThreshold.proposition_4_3 M hν2 φ hφ F hconv

theorem theorem_4_1 (M : TwoDScalingModel) (hν2 : M.ν_minus < 2)
    (a b : ℕ → ℝ) (hb : ∀ L, 0 < b L)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : ℝ → ℝ)
    (hconv : ConvergesInDist (fun k ω => (pcL (M.Γ (φ k)) ω - a (φ k)) / b (φ k)) F) :
    ¬ IsNonDegenerateGaussianCDF F :=
  PercolationThreshold.theorem_4_1 M hν2 a b hb φ hφ F hconv

theorem theorem_1_8 (M : TwoDScalingModel) (hν2 : M.ν_minus < 2)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : ℝ → ℝ)
    (hconv : ConvergesInDist
      (fun k ω => (pcL (M.Γ (φ k)) ω - expUnif (pcL (M.Γ (φ k)))) / stdUnif (pcL (M.Γ (φ k)))) F) :
    ¬ IsNonDegenerateGaussianCDF F :=
  PercolationThreshold.theorem_1_8 M hν2 φ hφ F hconv

end BerlyandWehr1997
