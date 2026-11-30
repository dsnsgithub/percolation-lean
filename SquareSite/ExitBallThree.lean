module

public import SquareSite.ExitEnumeration

@[expose] public section

namespace SquareSite

/-- Cells of the radius-three Manhattan ball: the first 25 are the domain, the rest its exterior neighbours. -/
def ballThreeCells : List Site := [(0, 0), (-1, 0), (0, -1), (0, 1), (1, 0), (-2, 0), (-1, -1), (-1, 1), (0, -2), (0, 2), (1, -1), (1, 1), (2, 0), (-3, 0), (-2, -1), (-2, 1), (-1, -2), (-1, 2), (0, -3), (0, 3), (1, -2), (1, 2), (2, -1), (2, 1), (3, 0), (-4, 0), (-3, 1), (-3, -1), (-2, -2), (-2, 2), (-1, -3), (-1, 3), (1, -3), (0, -4), (1, 3), (0, 4), (2, -2), (2, 2), (3, -1), (3, 1), (4, 0)]

def ballThreePos (i : ℕ) : Site := ballThreeCells.getD i (0,0)

def ballThreeTable : ℕ := 314596299270649256856426396019627532740601876856627839230741889316647196699979149448421662056465220995115405693612592498396196547807010173361582112674391017474867416048774246065082171121302195137116515191778893011380632305424477263307935269142420060952985506398660525212613436241892116260314935586448522346526

theorem ballThree_data : DomainData ballThreePos ballThreeTable 41 25 := by
  refine ⟨by decide +kernel, by decide, by decide, ?_, ?_, ?_⟩ <;> decide +kernel

theorem ballThree_domain : indexedDomain ballThreePos 25 = ball 3 := by decide +kernel

theorem ballThree_run : explore ballThreeTable 41 25 31 80 26 1 0 (tblAt ballThreeTable 41 0) 1 0 < 80 ^ 25 := by
  decide +kernel

theorem ballThree_bound : exitCost (indexedDomain ballThreePos 25) ((31 : ℕ) / (80 : ℕ) : ℝ) < 1 ∧
    ((31 : ℕ) / (80 : ℕ) : ℝ) ≤ (criticalProbability : ℝ) :=
  lower_bound_of_explore ballThree_data (by norm_num) (by norm_num) ballThree_run

end SquareSite
