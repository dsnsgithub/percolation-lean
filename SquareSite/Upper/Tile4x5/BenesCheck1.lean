import SquareSite.Upper.Tile4x5.BenesCheck1L
import SquareSite.Upper.Tile4x5.BenesCheck1R

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

theorem sumBTree_mid1_eq_mid2 (F : ℕ → ℝ) : sumBTree 32 2048 F tMid1 = sumBTree 32 2048 F tMid2 := by
  rw [sumBTree_split F tMid1 rfl, sumBTree_split F tMid2 rfl,
      sumBTree_mid1_eq_mid2_L F, sumBTree_mid1_eq_mid2_R F]

end SquareSite.Upper.Tile4x5
