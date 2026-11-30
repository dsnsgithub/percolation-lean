module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic

/-! An abstract adaptive batch exploration with history-dependent monotone couplings.
This models the step "connecting successive batches through the full exploration history"
of `square_site_percolation_bound.pdf` (docs branch), page 5, in finite horizon.

At a node the exploration reveals a batch `B` of fresh sites. The table `w ξ y` is a joint
mass of a comparison mask `ξ ⊆ B` and a recorded mask `y ⊆ B`. Its column sums are the
conditional law of the record given the public history; its row sums must be the
independent Bernoulli(q) law on `B`. The continuation `next y` may depend on the whole
recorded history, since each subtree carries its own tables. -/

@[expose] public section

namespace SquareSite.History

variable {V : Type*} [DecidableEq V]

inductive Explore (V : Type*) where
  | stop : Explore V
  | step (B : Finset V) (w : Finset V → Finset V → ℝ) (next : Finset V → Explore V) : Explore V

/-- Independent Bernoulli(q) mass of the open set `Z` on the sites `R`. -/
def prodMass (q : ℝ) (R Z : Finset V) : ℝ := ∏ v ∈ R, if v ∈ Z then q else 1 - q

/-- Well-formedness relative to the set `R` of still-unrevealed sites: every batch is fresh,
every table is a nonnegative monotone coupling whose comparison marginal is the product law. -/
def WellFormed (q : ℝ) : Explore V → Finset V → Prop
  | .stop, _ => True
  | .step B w next, R => B ⊆ R ∧
      (∀ ξ ∈ B.powerset, ∑ y ∈ B.powerset, w ξ y = prodMass q B ξ) ∧
      (∀ ξ y, w ξ y ≠ 0 → ξ ⊆ y) ∧ (∀ ξ y, 0 ≤ w ξ y) ∧
      ∀ y, WellFormed q (next y) (R \ B)

/-- Expectation under the joint law of `f Y D X`: `Y` is the union of the recorded
successes, `D` the set of revealed sites, `X` the comparison open set (revealed
comparison draws, then fresh independent reserves on the unrevealed sites `R`). -/
def joint (q : ℝ) : Explore V → Finset V → Finset V → Finset V → Finset V →
    (Finset V → Finset V → Finset V → ℝ) → ℝ
  | .stop, R, Y, D, X, f => ∑ Z ∈ R.powerset, prodMass q R Z * f Y D (X ∪ Z)
  | .step B w next, R, Y, D, X, f => ∑ ξ ∈ B.powerset, ∑ y ∈ B.powerset,
      w ξ y * joint q (next y) (R \ B) (Y ∪ y) (D ∪ B) (X ∪ ξ) f

/-- Expectation for the recorded process alone, whose step law is the column sums. -/
def recordExpect : Explore V → Finset V → Finset V → (Finset V → Finset V → ℝ) → ℝ
  | .stop, Y, D, g => g Y D
  | .step B w next, Y, D, g => ∑ y ∈ B.powerset,
      (∑ ξ ∈ B.powerset, w ξ y) * recordExpect (next y) (Y ∪ y) (D ∪ B) g

/-- The slots whose site lies in `ξ`. -/
def pull (φ : ℕ → V) (k : ℕ) (ξ : Finset V) : Finset ℕ := (Finset.range k).filter fun i ↦ φ i ∈ ξ

/-- The site-level table of a slot table. -/
def relabel (φ : ℕ → V) (k : ℕ) (w : Finset ℕ → Finset ℕ → ℝ) (ξ y : Finset V) : ℝ :=
  if ξ ⊆ (Finset.range k).image φ ∧ y ⊆ (Finset.range k).image φ then w (pull φ k ξ) (pull φ k y) else 0

end SquareSite.History
