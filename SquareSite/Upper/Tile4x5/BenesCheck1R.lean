import SquareSite.Upper.Tile4x5.BenesCheck1L

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem benes_check_1R :
    BTree.checkEq 9 (applyBenes 32 2048 (btreeRight tMid1) (rightStages benesStages_1)) (btreeRight tMid2) = true := rfl

theorem sumBTree_mid1_eq_mid2_R (F : ℕ → ℝ) :
    sumBTree 32 2048 F (btreeRight tMid1) = sumBTree 32 2048 F (btreeRight tMid2) :=
  sumBTree_eq_of_benes (by omega) F benes_check_1R

end SquareSite.Upper.Tile4x5
