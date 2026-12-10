import Statements
import PercolationThreshold.NonGaussian

/-!
# Solution: Unconditional Non-Gaussianity & `ν < 2` for 2D Site Percolation on ℤ²

Target proofs for `SquareSite.percolation_threshold_limit_non_gaussian`,
`SquareSite.percolation_threshold_standardized_limit_non_gaussian`, and
`SquareSite.correlation_length_exponent_lt_two` from `Challenge.lean`.
-/

open Filter Topology

namespace SquareSite

theorem percolation_threshold_limit_non_gaussian :
    ∀ (L : ℕ → ℕ), StrictMono L →
    ∀ (a b : ℕ → ℝ), (∀ k, 0 < b k) →
    ∀ Φ : ℝ → ℝ, IsDistributionFunction Φ →
      ConvergesInDistribution (fun k x ↦ normalizedCDF (L k) (a k) (b k) x) Φ →
      ¬ IsNondegenerateGaussianCDF Φ := by
  sorry

theorem percolation_threshold_standardized_limit_non_gaussian :
    ∀ (L : ℕ → ℕ), StrictMono L →
    ∀ Φ : ℝ → ℝ, IsDistributionFunction Φ →
      ConvergesInDistribution
        (fun k x ↦ normalizedCDF (L k) (thresholdMean (L k)) (thresholdStd (L k)) x) Φ →
      ¬ IsNondegenerateGaussianCDF Φ := by
  sorry

theorem correlation_length_exponent_lt_two :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ ν < (2 : ℝ), ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ p : ℝ, p ≠ (criticalProbability : ℝ) →
          |p - (criticalProbability : ℝ)| < δ →
          corrLen ε p ≤ C * |p - (criticalProbability : ℝ)| ^ (-ν) := by
  sorry

end SquareSite
