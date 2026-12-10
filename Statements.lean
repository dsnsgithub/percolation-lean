module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Site percolation on the square lattice ℤ²

This file is the whole model. Every site gets an independent uniform mark in [0,1]; a site is
open at level `p` when its mark is at most `p`, so the open sites are independent Bernoulli(p).

It also defines the finite-volume percolation threshold `p_c^{(L)}`, crossing probabilities
`π_L(p)`, and correlation length `L₀(p, ε)`. -/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal Classical

namespace SquareSite

abbrev Site := ℤ × ℤ

/-- Nearest-neighbour adjacency: the sites differ by one step along exactly one axis. -/
def Adj (a b : Site) : Prop := |a.1 - b.1| + |a.2 - b.2| = 1

/-- Sites joined to the origin by a path of open sites, origin included.
Empty when the origin is closed. -/
def Reach (isOpen : Site → Prop) (z : Site) : Prop :=
  isOpen (0, 0) ∧ Relation.ReflTransGen (fun a b ↦ Adj a b ∧ isOpen b) (0, 0) z

/-- Independent uniform marks on all sites. -/
noncomputable def marks : Measure (Site → unitInterval) :=
  Measure.infinitePi fun _ : Site ↦ (volume : Measure unitInterval)

/-- Probability that the origin lies in an infinite open cluster at level `p`. -/
noncomputable def theta (p : unitInterval) : ℝ :=
  marks.real {u | Set.Infinite {z | Reach (fun w ↦ u w ≤ p) z}}

/-- The percolation threshold. The set is nonempty (`theta 1 = 1`), so the infimum in the
complete lattice [0,1] involves no junk value. -/
noncomputable def criticalProbability : unitInterval := sInf {p | 0 < theta p}

/-! ## Finite-volume box Λ_L = [0, L]² ∩ ℤ² and p_c^{(L)} -/

/-- Sites of Λ_L = [0, L]² ∩ ℤ²; first coordinate = horizontal. -/
abbrev BoxSite (L : ℕ) := Fin (L + 1) × Fin (L + 1)

/-- Embed a box site into `ℤ × ℤ`. -/
def BoxSite.toSite {L : ℕ} (u : BoxSite L) : Site := ((u.1 : ℤ), (u.2 : ℤ))

/-- `n = n(L)`, the total number of sites in Λ_L. -/
def NumSites (L : ℕ) : ℕ := Fintype.card (BoxSite L)

/-- The sites in `S` contain an open L-R crossing of Λ_L: a path of `S`-sites from `{x = 0}`
to `{x = L}`. -/
def HasLRCrossing {L : ℕ} (S : Set (BoxSite L)) : Prop :=
  ∃ u v : BoxSite L, u.1 = 0 ∧ v.1 = Fin.last L ∧ u ∈ S ∧
    Relation.ReflTransGen (fun a b ↦ b ∈ S ∧ Adj a.toSite b.toSite) u v

/-- Ordered sequences `ω = (ω₁, …, ω_n)` of all sites of Λ_L (`n!` elements). -/
abbrev SiteSeq (L : ℕ) := Fin (NumSites L) ≃ BoxSite L

/-- `{ω₁, …, ω_i}`: the sites open after `i` steps. -/
def prefixSet {L : ℕ} (ω : SiteSeq L) (i : ℕ) : Set (BoxSite L) :=
  {s | ∃ j : Fin (NumSites L), j.val < i ∧ ω j = s}

/-- `i_c`: least `i` such that `{ω₁, …, ω_i}` contains an L-R crossing. -/
noncomputable def critIndex {L : ℕ} (ω : SiteSeq L) : ℕ :=
  sInf {i : ℕ | HasLRCrossing (prefixSet ω i)}

/-- `p_c^{(L)}(ω) = i_c / n`. -/
noncomputable def finitePc (L : ℕ) (ω : SiteSeq L) : ℝ :=
  (critIndex ω : ℝ) / (NumSites L : ℝ)

/-- Expectation under the uniform measure `P` on `SiteSeq L`. -/
noncomputable def expect (L : ℕ) (f : SiteSeq L → ℝ) : ℝ :=
  (∑ ω : SiteSeq L, f ω) / (Fintype.card (SiteSeq L) : ℝ)

/-- `P[p_c^{(L)} ≤ x]`. -/
noncomputable def thresholdCDF (L : ℕ) (x : ℝ) : ℝ :=
  expect L (fun ω ↦ if finitePc L ω ≤ x then 1 else 0)

/-- `E[p_c^{(L)}]`. -/
noncomputable def thresholdMean (L : ℕ) : ℝ := expect L (finitePc L)

/-- `σ_L = √Var[p_c^{(L)}]`. -/
noncomputable def thresholdStd (L : ℕ) : ℝ :=
  Real.sqrt (expect L (fun ω ↦ (finitePc L ω - thresholdMean L) ^ 2))

/-- `P[(p_c^{(L)} - a) / b ≤ x]`, for `b > 0`. -/
noncomputable def normalizedCDF (L : ℕ) (a b x : ℝ) : ℝ := thresholdCDF L (a + b * x)

/-! ## Crossing probability and correlation length -/

/-- `π_L(p)`: probability of an open L-R crossing of Λ_L at site-occupation probability `p`. -/
noncomputable def crossProb (L : ℕ) (p : ℝ) : ℝ :=
  ∑ S : Finset (BoxSite L),
    if HasLRCrossing (↑S : Set (BoxSite L))
    then p ^ S.card * (1 - p) ^ (NumSites L - S.card) else 0

/-- `L₀(p, ε)` (Definition 1.4): least `L ≥ 1` with `π_L(p) ≤ ε` if `p < p_c`,
least `L ≥ 1` with `1 - π_L(p) ≤ ε` if `p ≥ p_c`. -/
noncomputable def corrLen (ε p : ℝ) : ℝ :=
  if p < (criticalProbability : ℝ) then
    ((sInf {L : ℕ | 1 ≤ L ∧ crossProb L p ≤ ε} : ℕ) : ℝ)
  else
    ((sInf {L : ℕ | 1 ≤ L ∧ 1 - crossProb L p ≤ ε} : ℕ) : ℝ)

/-! ## Limit laws and "Gaussian" -/

/-- `Φ : ℝ → ℝ` is a (proper, right-continuous) probability distribution function. -/
def IsDistributionFunction (Φ : ℝ → ℝ) : Prop :=
  Monotone Φ ∧ (∀ x, ContinuousWithinAt Φ (Set.Ici x) x) ∧
  Tendsto Φ atBot (𝓝 0) ∧ Tendsto Φ atTop (𝓝 1)

/-- `F_k → Φ` in distribution: pointwise convergence at continuity points of `Φ`. -/
def ConvergesInDistribution (F : ℕ → ℝ → ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ x, ContinuousAt Φ x → Tendsto (fun k ↦ F k x) atTop (𝓝 (Φ x))

/-- `Φ` is the CDF of `N(m, v)` with `v ≠ 0`. -/
def IsNondegenerateGaussianCDF (Φ : ℝ → ℝ) : Prop :=
  ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0 ∧ ∀ x, Φ x = (gaussianReal m v (Set.Iic x)).toReal

end SquareSite
