import SquareSite.Upper.Tile4x5.TreeMid1
import SquareSite.Upper.Tile4x5.TreeMid2
import SquareSite.Upper.Tile4x5.Benes1

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

def btreeLeft : BTree ℕ → BTree ℕ | .node l _ => l | t => t
def btreeRight : BTree ℕ → BTree ℕ | .node _ r => r | t => t

def leftStages (ss : List BenesStage) : List BenesStage :=
  ss.map fun | .inner d ms => .inner d (btreeLeft ms) | s => s

def rightStages (ss : List BenesStage) : List BenesStage :=
  ss.map fun | .inner d ms => .inner d (btreeRight ms) | s => s

theorem sumBTree_split {W K : ℕ} (F : ℕ → ℝ) (t : BTree ℕ)
    (h : match t with | .node _ _ => true | .leaf _ => false) :
    sumBTree W K F t = sumBTree W K F (btreeLeft t) + sumBTree W K F (btreeRight t) := by
  cases t with
  | leaf _ => cases h
  | node l r => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem benes_check_1L :
    BTree.checkEq 9 (applyBenes 32 2048 (btreeLeft tMid1) (leftStages benesStages_1)) (btreeLeft tMid2) = true := rfl

theorem sumBTree_mid1_eq_mid2_L (F : ℕ → ℝ) :
    sumBTree 32 2048 F (btreeLeft tMid1) = sumBTree 32 2048 F (btreeLeft tMid2) :=
  sumBTree_eq_of_benes (by omega) F benes_check_1L

end SquareSite.Upper.Tile4x5
