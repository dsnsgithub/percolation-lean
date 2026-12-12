import SquareSite.Upper.Tile4x5.BenesCheck2L

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem benes_check_2R :
    BTree.checkEq 9 (applyBenes 32 2048 (btreeRight tMid2) (rightStages benesStages_2)) (btreeRight tMid3) = true := rfl

theorem sumBTree_mid2_eq_mid3_R (F : ℕ → ℝ) :
    sumBTree 32 2048 F (btreeRight tMid2) = sumBTree 32 2048 F (btreeRight tMid3) :=
  sumBTree_eq_of_benes (by omega) F benes_check_2R

end SquareSite.Upper.Tile4x5
