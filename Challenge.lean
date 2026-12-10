module

public import Statements

/-! Unconditional non-Gaussianity and correlation-length exponent `ν < 2`
for site percolation on the square lattice `ℤ²`. -/

public section

open Filter Topology

namespace SquareSite

/-- **Theorem 4.1 (unconditional).** For every affine normalization `(p_c^{(L_k)} - a_k) / b_k`
along any subsequence `L_k`, any limit distribution function `Φ` is not a nondegenerate Gaussian CDF. -/
theorem percolation_threshold_limit_non_gaussian :
    ∀ (L : ℕ → ℕ), StrictMono L →
    ∀ (a b : ℕ → ℝ), (∀ k, 0 < b k) →
    ∀ Φ : ℝ → ℝ, IsDistributionFunction Φ →
      ConvergesInDistribution (fun k x ↦ normalizedCDF (L k) (a k) (b k) x) Φ →
      ¬ IsNondegenerateGaussianCDF Φ := by
  sorry

/-- **Theorem 1.8 (unconditional).** Same conclusion for the standardization
`(p_c^{(L)} - E[p_c^{(L)}]) / σ_L` (and all its subsequences). -/
theorem percolation_threshold_standardized_limit_non_gaussian :
    ∀ (L : ℕ → ℕ), StrictMono L →
    ∀ Φ : ℝ → ℝ, IsDistributionFunction Φ →
      ConvergesInDistribution
        (fun k x ↦ normalizedCDF (L k) (thresholdMean (L k)) (thresholdStd (L k)) x) Φ →
      ¬ IsNondegenerateGaussianCDF Φ := by
  sorry

/-- **Correlation-length exponent `ν < 2`.** At sufficiently small crossing scale `ε`,
the finite-size correlation length `L₀(p, ε)` grows strictly slower than `|p - p_c|^{-2}`
as `p → p_c`. -/
theorem correlation_length_exponent_lt_two :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ ν < (2 : ℝ), ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ p : ℝ, p ≠ (criticalProbability : ℝ) →
          |p - (criticalProbability : ℝ)| < δ →
          corrLen ε p ≤ C * |p - (criticalProbability : ℝ)| ^ (-ν) := by
  sorry

end SquareSite
