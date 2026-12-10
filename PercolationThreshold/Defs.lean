import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions for Berlyand & Wehr (1997)

Formalization of the definitions and model structures from:
Leonid Berlyand and Jan Wehr,
"Non-Gaussian Limiting Behavior of the Percolation Threshold in a Large System",
*Communications in Mathematical Physics* 185, 73–92 (1997).

This module is shared between `Challenge.lean` and `Solution.lean` so that
`lake comparator` verifies exact definitional equality of all theorem statements.
-/

open scoped BigOperators Topology
open Filter Finset

namespace PercolationThreshold

/-! ### 1. Finite-Volume Percolation Threshold (Definition 1.1 & Section 2) -/

/-- An increasing (monotone) nontrivial event `Γ` on bond configurations in a finite box
with `n` bonds (`Fin n`), such as the existence of an open left-to-right (L-R) crossing. -/
structure IncreasingEvent (n : ℕ) where
  event : Finset (Fin n) → Prop
  dec : DecidablePred event
  not_empty : ¬ event ∅
  univ_mem : event Finset.univ
  mono : ∀ {s t : Finset (Fin n)}, s ⊆ t → event s → event t

attribute [instance] IncreasingEvent.dec

/-- The set of the first `i` bonds opened in an ordered sequence `ω : Equiv.Perm (Fin n)`. -/
def initialBonds {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun j : Fin n => j.val < i)).image ω

lemma initialBonds_eq_univ {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    initialBonds ω n = Finset.univ := by
  ext x
  simp only [initialBonds, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact ⟨ω.symm x, (ω.symm x).isLt, ω.apply_symm_apply x⟩

lemma exists_crossing_step {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) :
    ∃ i : ℕ, Γ.event (initialBonds ω i) :=
  ⟨n, by rw [initialBonds_eq_univ]; exact Γ.univ_mem⟩

/-- **Definition 1.1**: For an ordered sequence `ω ∈ Ω_n` of the `n` bonds in `Λ_L`,
`ic Γ ω` is the smallest `i` such that `{ω_1, ..., ω_i}` forms an L-R crossing. -/
noncomputable def ic {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) : ℕ :=
  Nat.find (exists_crossing_step Γ ω)

/-- **Definition 1.1 (Eq. 1.1)**: The finite-volume percolation threshold
`p_c^{(L)}(ω) = i_c(ω) / n`. -/
noncomputable def pcL {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) : ℝ :=
  (ic Γ ω : ℝ) / (n : ℝ)

/-- Uniform probability `P[E]` on `Ω_n = Equiv.Perm (Fin n)`, assigning `1 / n!` to each
ordered sequence of bonds. -/
noncomputable def probUnif {n : ℕ} (E : Equiv.Perm (Fin n) → Prop) : ℝ :=
  haveI := Classical.decPred E
  ((Finset.univ.filter E).card : ℝ) / ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ)

/-- Expectation `E[X]` under the uniform measure on `Ω_n`. -/
noncomputable def expUnif {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ ω : Equiv.Perm (Fin n), X ω) / ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ)

/-- Variance `Var[X] = E[(X - E[X])^2]` under the uniform measure on `Ω_n`. -/
noncomputable def varUnif {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  expUnif (fun ω => (X ω - expUnif X) ^ 2)

/-- Standard deviation `σ = √Var[X]` under the uniform measure on `Ω_n`. -/
noncomputable def stdUnif {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  Real.sqrt (varUnif X)

/-- Product Bernoulli probability `P_p[E]` on bond configurations `Finset (Fin n)`. -/
noncomputable def probBernoulli {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) : ℝ :=
  haveI := Classical.decPred E
  ∑ s ∈ Finset.univ.filter E, p ^ s.card * (1 - p) ^ (n - s.card)

/-- Crossing probability `π_L(p) = P_p[Γ]`. -/
noncomputable def crossingProb {n : ℕ} (Γ : IncreasingEvent n) (p : ℝ) : ℝ :=
  probBernoulli p Γ.event

/-- `A_k`: event that there are exactly `k` open bonds. -/
def eventExact {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Prop := s.card = k

/-- `Ā_k`: event that there are at least `k` open bonds. -/
def eventAtLeast {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Prop := k ≤ s.card

/-- `Ã_k`: event that there are at most `k` open bonds. -/
def eventAtMost {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Prop := s.card ≤ k

/-! ### 2. Asymptotic Equivalence & Regular Variation (Definitions 1.3–1.5, Assumption 1.1) -/

/-- **Definition 1.3 (Eq. 1.4)**: Asymptotic equivalence `f ≍ g` as `p → p_c` from the left
(`p < p_c`): there exist `a, A > 0` and a left neighborhood of `p_c` on which
`a * g p ≤ f p ≤ A * g p`. -/
def AsympEquivLeft (f g : ℝ → ℝ) (pc : ℝ) : Prop :=
  ∃ a > 0, ∃ A > 0, ∃ δ > 0, ∀ p, pc - δ < p → p < pc →
    a * g p ≤ f p ∧ f p ≤ A * g p

/-- Asymptotic equivalence `f ≍ g` in a punctured neighborhood of `p_c`. -/
def AsympEquivAt (f g : ℝ → ℝ) (pc : ℝ) : Prop :=
  ∃ a > 0, ∃ A > 0, ∃ δ > 0, ∀ p, 0 < |p - pc| → |p - pc| < δ →
    a * g p ≤ f p ∧ f p ≤ A * g p

/-- Asymptotic equivalence of sequences `u ≍ v` as `L → ∞`. -/
def AsympEquivSeq (u v : ℕ → ℝ) : Prop :=
  ∃ a > 0, ∃ A > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀, a * v L ≤ u L ∧ u L ≤ A * v L

/-- **Definition 1.2 (Eq. 1.3)**: Inverse correlation length `ζ(p)⁻¹ = -lim_{L→∞} (log τ_L(p))/L`. -/
noncomputable def zetaInv (τ : ℕ → ℝ → ℝ) (p : ℝ) : ℝ :=
  - Filter.limsup (fun L : ℕ => Real.log (τ L p) / (L : ℝ)) atTop

/-- **Proposition 1.1 (Eq. 1.5)**: Crossing-based inverse correlation length
`ξ(p)⁻¹ = -limsup_{L→∞} (log π_L(p))/L`. -/
noncomputable def xiInv (π : ℕ → ℝ → ℝ) (p : ℝ) : ℝ :=
  - Filter.limsup (fun L : ℕ => Real.log (π L p) / (L : ℝ)) atTop

/-- **Definition 1.4**: Finite-size correlation length `L_0(p, ε)` for `p < p_c` (smallest `L ≥ 1`
with `π_L(p) ≤ ε`) and for `p > p_c` (smallest `L ≥ 1` with `1 - π_L(p) ≤ ε`). -/
noncomputable def L0 (π : ℕ → ℝ → ℝ) (pc ε p : ℝ) : ℕ :=
  if p < pc then
    sInf {L : ℕ | 0 < L ∧ π L p ≤ ε}
  else
    sInf {L : ℕ | 0 < L ∧ 1 - π L p ≤ ε}

/-- **Definition 1.5 (Eq. 1.15)**: Lower critical endpoint `p_c^-(L) = inf {p < p_c : L_0(p) > L}`. -/
noncomputable def pcMinus (L0_fn : ℝ → ℕ) (pc : ℝ) (L : ℝ) : ℝ :=
  sInf {p : ℝ | 0 < p ∧ p < pc ∧ L < (L0_fn p : ℝ)}

/-- **Definition 1.5 (Eq. 1.16)**: Upper critical endpoint `p_c^+(L) = sup {p > p_c : L_0(p) > L}`. -/
noncomputable def pcPlus (L0_fn : ℝ → ℕ) (pc : ℝ) (L : ℝ) : ℝ :=
  sSup {p : ℝ | pc < p ∧ p < 1 ∧ L < (L0_fn p : ℝ)}

/-- **Definition 1.5 (Eq. 1.18)**: Lower one-sided critical width `δ_-(L) = p_c - p_c^-(L)`. -/
noncomputable def deltaMinus (L0_fn : ℝ → ℕ) (pc : ℝ) (L : ℝ) : ℝ :=
  pc - pcMinus L0_fn pc L

/-- **Definition 1.5 (Eq. 1.19)**: Upper one-sided critical width `δ_+(L) = p_c^+(L) - p_c`. -/
noncomputable def deltaPlus (L0_fn : ℝ → ℕ) (pc : ℝ) (L : ℝ) : ℝ :=
  pcPlus L0_fn pc L - pc

/-- **Definition 1.5 (Eq. 1.17)**: Critical width `δ_0(L) = δ_-(L) + δ_+(L) = p_c^+(L) - p_c^-(L)`. -/
noncomputable def delta0 (L0_fn : ℝ → ℕ) (pc : ℝ) (L : ℝ) : ℝ :=
  deltaMinus L0_fn pc L + deltaPlus L0_fn pc L

/-- Slowly varying function at `0⁺` (Eq. 1.13). -/
def IsSlowlyVaryingAtZero (S : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < S t) ∧
  ∀ x > 0, Tendsto (fun t => S (t * x) / S t) (𝓝[>] 0) (𝓝 1)

/-- Regularly varying function at `0⁺` with index `α` (Assumption 1.1). -/
def IsRegularlyVaryingAtZero (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ x > 0, Tendsto (fun t => f (t * x) / f t) (𝓝[>] 0) (𝓝 (x ^ α))

/-- Regularly varying function at `+∞` with index `α` (Eq. 1.22). -/
def IsRegularlyVaryingAtTop (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ t > 0, Tendsto (fun L => f (t * L) / f L) atTop (𝓝 (t ^ α))

/-- **Karamata's Representation Theorem (Eq. A2.1)** for a slowly varying function `S` at `0⁺`. -/
structure KaramataRep (S : ℝ → ℝ) where
  a : ℝ → ℝ
  ε : ℝ → ℝ
  c : ℝ
  c_pos : 0 < c
  ε_tendsto : Tendsto ε (𝓝[>] 0) (𝓝 0)
  a_tendsto : Tendsto a (𝓝[>] 0) (𝓝 c)
  a_pos : ∀ x > 0, 0 < a x
  ε_integrable : ∀ x y, 0 < x → x ≤ y → y ≤ 1 →
    IntervalIntegrable (fun u => ε u / u) MeasureTheory.volume x y
  rep : ∀ x, 0 < x → x ≤ 1 →
    S x = a x * Real.exp (∫ u in x..1, ε u / u)

/-! ### 3. Percolation Model Structures -/

/-- A family of finite-volume percolation boxes `(Λ_L)_{L ∈ ℕ}` satisfying Theorem 1.2(1)–(2). -/
structure PercolationFamily where
  /-- Number of bonds `n(L)` in box `Λ_L`. -/
  n : ℕ → ℕ
  /-- Crossing event `Γ_L` in box `Λ_L`. -/
  Γ : ∀ L, IncreasingEvent (n L)
  /-- Critical density `0 < p_c < 1` (Theorem 1.1). -/
  pc : ℝ
  pc_pos : 0 < pc
  pc_lt_one : pc < 1
  /-- `n(L) → ∞` as `L → ∞`. -/
  n_pos : ∀ L, 0 < n L
  n_tendsto : Tendsto (fun L => (n L : ℝ)) atTop atTop
  /-- Theorem 1.2(1): for `p < p_c`, `π_L(p) → 0`. -/
  crossing_subcritical : ∀ p, 0 < p → p < pc →
    Tendsto (fun L => crossingProb (Γ L) p) atTop (𝓝 0)
  /-- Theorem 1.2(2): for `p > p_c`, `π_L(p) → 1`. -/
  crossing_supercritical : ∀ p, pc < p → p < 1 →
    Tendsto (fun L => crossingProb (Γ L) p) atTop (𝓝 1)

/-- **Rescaled threshold variable (Eq. 4.1)**: `η_L = (p_c^{(L)} - p_c) / δ_0(L)`. -/
noncomputable def etaL (F : PercolationFamily) (δ₀ : ℕ → ℝ) (L : ℕ)
    (ω : Equiv.Perm (Fin (F.n L))) : ℝ :=
  (pcL (F.Γ L) ω - F.pc) / δ₀ L

/-! ### 4. Convergence in Distribution & Gaussian CDF (Section 4) -/

/-- A valid cumulative distribution function on `ℝ`: monotone, right-continuous,
with limits `0` at `-∞` and `1` at `+∞`. -/
structure IsCDF (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  right_cont : ∀ x, ContinuousWithinAt F (Set.Ici x) x
  tendsto_bot : Tendsto F atBot (𝓝 0)
  tendsto_top : Tendsto F atTop (𝓝 1)

/-- Convergence in distribution of a sequence of finite-volume random variables `X_L`
to a distribution function `F` (convergence at all continuity points of `F`). -/
def ConvergesInDist {n : ℕ → ℕ} (X : ∀ L, Equiv.Perm (Fin (n L)) → ℝ) (F : ℝ → ℝ) : Prop :=
  IsCDF F ∧ ∀ y : ℝ, ContinuousAt F y →
    Tendsto (fun L => probUnif (fun ω => X L ω ≤ y)) atTop (𝓝 (F y))

/-- A degenerate (point-mass) CDF concentrated at a single constant `c`. -/
def IsDegenerateCDF (F : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, (∀ y < c, F y = 0) ∧ (∀ y > c, F y = 1)

/-- The CDF of a nondegenerate normal distribution `N(μ, σ²)` (`σ > 0`). -/
noncomputable def gaussianCDF (μ σ : ℝ) (y : ℝ) : ℝ :=
  (1 / (σ * Real.sqrt (2 * Real.pi))) *
    ∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))

/-- A CDF is a nondegenerate Gaussian CDF. -/
def IsNonDegenerateGaussianCDF (F : ℝ → ℝ) : Prop :=
  ∃ μ : ℝ, ∃ σ > 0, ∀ y : ℝ, F y = gaussianCDF μ σ y

/-! ### 5. Scaling & 2D Percolation Model Hypotheses (Sections 3–4, Appendices 1–2) -/

/-- Full scaling-regime percolation model (packaging Assumption 1.1, Harris condition,
and the 2D exponential bounds from Proposition A1.1). -/
structure ScalingPercolationModel extends PercolationFamily where
  /-- Spatial dimension `d ≥ 2`. -/
  d : ℕ
  d_ge_two : 2 ≤ d
  /-- Volume scaling `c_n L^d ≤ n(L) ≤ C_n L^d` for `L ≥ 1`. -/
  cn_lo : ℝ
  cn_hi : ℝ
  cn_lo_pos : 0 < cn_lo
  cn_hi_pos : 0 < cn_hi
  n_bounds : ∀ (L : ℕ), 1 ≤ L → cn_lo * (L : ℝ) ^ d ≤ (n L : ℝ) ∧ (n L : ℝ) ≤ cn_hi * (L : ℝ) ^ d
  /-- Small threshold `ε ∈ (0, 1/2)` in Definition 1.4. -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt_half : ε < 1 / 2
  /-- Correlation length `L_0(p) = L_0(p, ε)`. -/
  L0_fn : ℝ → ℕ := L0 (fun L p => crossingProb (Γ L) p) pc ε
  /-- `L_0(p) = L0 (fun L p => crossingProb (Γ L) p) pc ε p`. -/
  L0_eq : ∀ p, L0_fn p = L0 (fun L p => crossingProb (Γ L) p) pc ε p
  /-- Monotonicity of `π_L(p)` in `p` (Russo's formula, p. 74). -/
  crossing_mono : ∀ (L : ℕ), MonotoneOn (fun p => crossingProb (Γ L) p) (Set.Icc 0 1)
  /-- Critical exponents `ν_- > 0`, `ν_+ > 0` (Assumption 1.1). -/
  ν_minus : ℝ
  ν_plus : ℝ
  ν_minus_pos : 0 < ν_minus
  ν_plus_pos : 0 < ν_plus
  /-- Slowly varying factors `S_-`, `S_+` at `0⁺` (Eqs. 1.11–1.12). -/
  S_minus : ℝ → ℝ
  S_plus : ℝ → ℝ
  S_minus_sv : IsSlowlyVaryingAtZero S_minus
  S_plus_sv : IsSlowlyVaryingAtZero S_plus
  S_minus_karamata : KaramataRep S_minus
  S_plus_karamata : KaramataRep S_plus
  S_minus_bdd : ∀ z₀ > 0, ∃ M > 0, ∀ z ≥ z₀, S_minus z ≤ M
  S_plus_bdd : ∀ z₀ > 0, ∃ M > 0, ∀ z ≥ z₀, S_plus z ≤ M
  /-- Representation (1.12): `L_0(p_c - δ) = δ^{-ν_-} S_-(δ)` for `0 < δ < p_c`. -/
  L0_rep_minus : ∀ δ, 0 < δ → δ < pc →
    (L0_fn (pc - δ) : ℝ) = δ ^ (-ν_minus) * S_minus δ
  /-- Representation (1.11): `L_0(p_c + δ) = δ^{-ν_+} S_+(δ)` for `0 < δ < 1 - p_c`. -/
  L0_rep_plus : ∀ δ, 0 < δ → δ < 1 - pc →
    (L0_fn (pc + δ) : ℝ) = δ ^ (-ν_plus) * S_plus δ
  /-- `L_0(p) → ∞` as `p → p_c` (so critical intervals are nonempty for all `L ≥ 1`). -/
  L0_diverges_minus : ∀ L : ℝ, ∃ p, 0 < p ∧ p < pc ∧ L < (L0_fn p : ℝ)
  L0_diverges_plus : ∀ L : ℝ, ∃ p, pc < p ∧ p < 1 ∧ L < (L0_fn p : ℝ)
  /-- Critical widths are strictly positive and lie inside `(0, p_c)` and `(0, 1 - p_c)`. -/
  delta_minus_pos : ∀ (L : ℕ), 1 ≤ L → 0 < deltaMinus L0_fn pc L ∧ deltaMinus L0_fn pc L < pc
  delta_plus_pos : ∀ (L : ℕ), 1 ≤ L → 0 < deltaPlus L0_fn pc L ∧ deltaPlus L0_fn pc L < 1 - pc
  /-- For `p_c^-(L) < p < p_c`, `π_L(p) ≥ ε`, and for `p_c < p < p_c^+(L)`, `1 - π_L(p) ≥ ε`
  (directly from Definition 1.4 & 1.5). -/
  crossing_ge_eps_below : ∀ (L : ℕ), 1 ≤ L → ∀ p, pcMinus L0_fn pc L < p → p < pc →
    ε ≤ crossingProb (Γ L) p
  crossing_ge_eps_above : ∀ (L : ℕ), 1 ≤ L → ∀ p, pc < p → p < pcPlus L0_fn pc L →
    ε ≤ 1 - crossingProb (Γ L) p

/-- Two-dimensional scaling model: adds `d = 2`, `ν_- = ν_+ = ν` (Theorem 1.5),
Harris condition `ν > 1` (Kesten [16]), `δ_- ≍ δ_+` (Remark 3.1), and the exponential
crossing bounds (Proposition A1.1) both below and above `p_c` (by duality). -/
structure TwoDScalingModel extends ScalingPercolationModel where
  d_eq_two : d = 2
  ν_eq : ν_minus = ν_plus
  /-- Kesten [16]: `ν > 1` in `d = 2` (Harris condition `ν > 2/d`). -/
  ν_gt_one : 1 < ν_minus
  /-- Remark 3.1 (from Theorem 1.5): `δ_-(L) ≍ δ_+(L)`. -/
  delta_equiv : AsympEquivSeq (fun L => deltaMinus L0_fn pc L) (fun L => deltaPlus L0_fn pc L)
  /-- Exponential crossing bounds below `p_c` (Proposition A1.1). -/
  exp_k : ℝ
  exp_c1 : ℝ
  exp_c2 : ℝ
  exp_k_pos : 0 < exp_k
  exp_c1_pos : 0 < exp_c1
  exp_c2_pos : 0 < exp_c2
  crossing_exp_below : ∀ (L : ℕ), 1 ≤ L → ∀ p, 0 < p → p < pc →
    exp_k * Real.exp (-exp_c1 * (L : ℝ) / (L0_fn p : ℝ)) ≤ crossingProb (Γ L) p ∧
    crossingProb (Γ L) p ≤ Real.exp (-exp_c2 * (L : ℝ) / (L0_fn p : ℝ))
  /-- Exponential crossing bounds above `p_c` (dual of Proposition A1.1). -/
  crossing_exp_above : ∀ (L : ℕ), 1 ≤ L → ∀ p, pc < p → p < 1 →
    exp_k * Real.exp (-exp_c1 * (L : ℝ) / (L0_fn p : ℝ)) ≤ 1 - crossingProb (Γ L) p ∧
    1 - crossingProb (Γ L) p ≤ Real.exp (-exp_c2 * (L : ℝ) / (L0_fn p : ℝ))

end PercolationThreshold
