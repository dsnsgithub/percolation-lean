import SquareSite.Upper.Tile4x5.TreeMid2
import SquareSite.Upper.Tile4x5.TreeMid3
import SquareSite.Upper.Tile4x5.Benes2
import SquareSite.Upper.Tile4x5.BenesCheck1L

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem benes_check_2L :
    BTree.checkEq 9 (applyBenes 32 2048 (btreeLeft tMid2) (leftStages benesStages_2)) (btreeLeft tMid3) = true := rfl

theorem sumBTree_mid2_eq_mid3_L (F : ℕ → ℝ) :
    sumBTree 32 2048 F (btreeLeft tMid2) = sumBTree 32 2048 F (btreeLeft tMid3) :=
  sumBTree_eq_of_benes (by omega) F benes_check_2L

end SquareSite.Upper.Tile4x5
