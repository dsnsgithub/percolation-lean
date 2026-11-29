module

public import Mathlib.Basic.Real.Basic

/-! The (2,1), v = 1 test from the attached two-layer comparison.
All masses below use the note's convention of multiplying by the positive normalizer 1 + q. -/

@[expose] public section

namespace SquareSite.Comparison

def polynomial (q : ℝ) : ℝ :=
  125*q^7 - 250*q^6 - 125*q^5 - 2332*q^4 + 2648*q^3 + 2700*q^2 - 642*q - 708

/-- Probability of recording the minority bit and at least one majority bit in a fixed
parent state. Here u is the natural success probability of a majority child, d is the
probability of keeping a particular single child when both connect, and l₁, l₂ are the
minority success factors when exactly one or both majority successes are recorded. -/
def jointEvent (u d l₁ l₂ : ℝ) : ℝ :=
  2 * u * (1 - u + d*u) * l₁ + u^2 * (1 - 2*d) * l₂

/-- Observed mass minus the mass required by the Bernoulli(q) product comparison. -/
noncomputable def slack (q : ℝ) : ℝ :=
  let p := 1 - q
  let u := 1 - q^2
  let l₁ := p * (1 + 13/24*q)
  let l₂ := p * (1 + q)
  q * jointEvent p 0 l₁ l₂ + q * jointEvent u (5/36) p p +
    p * jointEvent u (6/59) l₁ l₂ - (1 + q) * q * (1 - (1 - q)^2)

/-- At the first child of a two-open root the weights of W, S, C are q, q, 1-q.
For one specified outgoing majority edge, a W parent needs one specified child site.
Either of the other parents can use either child site. Each r is the conditional
retention probability given the parent state and a natural success. -/
def singleEdgeMass (q rW rS rC : ℝ) : ℝ :=
  q * (1-q) * rW + q * (1-q^2) * rS + (1-q) * (1-q^2) * rC

end SquareSite.Comparison
