import SquareSite.Upper.Tile4x5.TreeMid3
import SquareSite.Upper.Tile4x5.TreeB
import SquareSite.Upper.Tile4x5.Benes3

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem benes_check_3 : BTree.checkEq 10 (applyBenes 32 2048 tMid3 benesStages_3) tB = true := rfl

theorem sumBTree_mid3_eq_tB (F : ℕ → ℝ) : sumBTree 32 2048 F tMid3 = sumBTree 32 2048 F tB :=
  sumBTree_eq_of_benes (by omega) F benes_check_3

end SquareSite.Upper.Tile4x5
