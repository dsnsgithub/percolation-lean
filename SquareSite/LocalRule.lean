module

public import SquareSite.LocalRuleModel

public section

namespace SquareSite.Comparison.Local

/-- The record likelihoods `maskMass` used by all local tests are exactly the probabilities
produced by the hidden rule, for both orientations, at the tuned parameters. -/
theorem tuned_hidden_rule :
    ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent), ∀ o ∈ ({true, false} : Finset Bool),
      ∀ y ∈ s.masks, hiddenMass (5592361/10000000) (54253476/100000000) tunedSettings s a o y =
        maskMass (5592361/10000000) (54253476/100000000) s y a tunedSettings := by
  decide +kernel

/-- The same identity for the revised rule at `q = 279613/500000`, `h = 45/83`. -/
theorem revised_hidden_rule :
    ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent), ∀ o ∈ ({true, false} : Finset Bool),
      ∀ y ∈ s.masks, hiddenMass (279613/500000) (45/83) {} s a o y =
        maskMass (279613/500000) (45/83) s y a {} := by
  decide +kernel

end SquareSite.Comparison.Local
