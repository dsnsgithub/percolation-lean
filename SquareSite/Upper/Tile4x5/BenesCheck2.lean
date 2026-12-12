import SquareSite.Upper.Tile4x5.BenesCheck2L
import SquareSite.Upper.Tile4x5.BenesCheck2R

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

theorem sumBTree_mid2_eq_mid3 (F : ℕ → ℝ) : sumBTree 32 2048 F tMid2 = sumBTree 32 2048 F tMid3 := by
  rw [sumBTree_split F tMid2 rfl, sumBTree_split F tMid3 rfl,
      sumBTree_mid2_eq_mid3_L F, sumBTree_mid2_eq_mid3_R F]

end SquareSite.Upper.Tile4x5
