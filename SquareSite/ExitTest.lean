module

public import SquareSite.ExitEnumeration

@[expose] public section

namespace SquareSite

/-- Cells of the radius-two ball: the first 13 are the domain, the rest its exterior neighbours. -/
def ballTwoCells : List Site := [(0, 0), (-1, 0), (0, -1), (0, 1), (1, 0), (-2, 0), (-1, -1), (-1, 1), (0, -2), (0, 2), (1, -1), (1, 1), (2, 0), (-3, 0), (-2, 1), (-2, -1), (-1, -2), (-1, 2), (1, -2), (0, -3), (1, 2), (0, 3), (2, -1), (2, 1), (3, 0)]

def ballTwoPos (i : ℕ) : Site := ballTwoCells.getD i (0,0)

def ballTwoTable : ℕ := 59807670171278937067452488613509200316992597147582918176601122327329427121135452719055983632973854

theorem ballTwo_data : DomainData ballTwoPos ballTwoTable 25 13 := by
  refine ⟨by decide +kernel, by decide, by decide, ?_, ?_, ?_⟩ <;> decide +kernel

theorem ballTwo_domain : indexedDomain ballTwoPos 13 = ball 2 := by decide +kernel

theorem ballTwo_run : explore ballTwoTable 25 13 71 200 14 1 0 (tblAt ballTwoTable 25 0) 1 0 < 200 ^ 13 := by
  decide +kernel

theorem ballTwo_bound : exitCost (indexedDomain ballTwoPos 13) ((71 : ℕ) / (200 : ℕ) : ℝ) < 1 ∧
    ((71 : ℕ) / (200 : ℕ) : ℝ) ≤ (criticalProbability : ℝ) :=
  lower_bound_of_explore ballTwo_data (by norm_num) (by norm_num) ballTwo_run

/-- Cells of the 4x4 square: the first 16 are the domain, the rest its exterior neighbours. -/
def sq4Cells : List Site := [(0, 0), (-1, 0), (0, -1), (0, 1), (1, 0), (-1, -1), (-1, 1), (0, 2), (1, -1), (1, 1), (2, 0), (-1, 2), (1, 2), (2, -1), (2, 1), (2, 2), (-2, 0), (0, -2), (-2, -1), (-1, -2), (-2, 1), (0, 3), (1, -2), (3, 0), (-2, 2), (-1, 3), (1, 3), (3, -1), (2, -2), (3, 1), (3, 2), (2, 3)]

def sq4Pos (i : ℕ) : Site := sq4Cells.getD i (0,0)

def sq4Table : ℕ := 10055919881257501798534656056207302356779023434177594698742344484151342204411454190467816846981042097219833737173914663358939438888595274618078449622843422

theorem sq4_data : DomainData sq4Pos sq4Table 32 16 := by
  refine ⟨by decide +kernel, by decide, by decide, ?_, ?_, ?_⟩ <;> decide +kernel

theorem sq4_run : explore sq4Table 32 16 91 250 17 1 0 (tblAt sq4Table 32 0) 1 0 < 250 ^ 16 := by
  decide +kernel

theorem sq4_bound : exitCost (indexedDomain sq4Pos 16) ((91 : ℕ) / (250 : ℕ) : ℝ) < 1 ∧
    ((91 : ℕ) / (250 : ℕ) : ℝ) ≤ (criticalProbability : ℝ) :=
  lower_bound_of_explore sq4_data (by norm_num) (by norm_num) sq4_run

end SquareSite
