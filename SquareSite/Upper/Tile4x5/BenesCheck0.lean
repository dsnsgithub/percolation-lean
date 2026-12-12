import SquareSite.Upper.Tile4x5.TreeA
import SquareSite.Upper.Tile4x5.TreeMid1
import SquareSite.Upper.Tile4x5.Benes0

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem benes_check_0 : BTree.checkEq 10 (applyBenes 32 2048 tA benesStages_0) tMid1 = true := rfl

theorem sumBTree_tA_eq_mid1 (F : ℕ → ℝ) : sumBTree 32 2048 F tA = sumBTree 32 2048 F tMid1 :=
  sumBTree_eq_of_benes (by omega) F benes_check_0

end SquareSite.Upper.Tile4x5
