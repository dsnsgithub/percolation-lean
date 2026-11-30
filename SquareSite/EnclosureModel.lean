module

public import SquareSite.Model

/-! A second explicit rational: the integral of the finite cluster-size polynomial. -/

@[expose] public section

namespace SquareSite

/-- The integral over p of the probability that the origin cluster has more than n sites,
as a finite rational factorial sum. -/
def tailMoment (n : ℕ) : ℚ :=
  ∑ a ∈ clusterSizeMasks n, weight a.card ((ball n) \ a).card

end SquareSite
