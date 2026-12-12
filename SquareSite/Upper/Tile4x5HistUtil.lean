import SquareSite.Upper.Tile4x5FusedHist

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

theorem stepLeafRange_trans (ft : FTrie) (steps : List StepDemandInfo)
    (leafRuns : ℕ → List (ℕ × ℕ × ℕ)) {lo c1 c2 lo2 c12 : ℕ} {s0 s1 s2 : HistState}
    (h1 : stepLeafRange ft steps leafRuns lo c1 s0 = some s1)
    (h2 : stepLeafRange ft steps leafRuns lo2 c2 s1 = some s2)
    (hlo : lo + c1 = lo2 := by rfl) (hc : c1 + c2 = c12 := by rfl) :
    stepLeafRange ft steps leafRuns lo c12 s0 = some s2 := by
  subst hc; subst hlo
  rw [stepLeafRange_add, h1]
  exact h2

end SquareSite.Upper.Tile4x5
