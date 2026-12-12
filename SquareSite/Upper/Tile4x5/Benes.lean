import SquareSite.Upper.Tile4x5.BenesCheck0
import SquareSite.Upper.Tile4x5.BenesCheck1
import SquareSite.Upper.Tile4x5.BenesCheck2
import SquareSite.Upper.Tile4x5.BenesCheck3

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes

theorem sumBTree_tA_eq_tB (F : ℕ → ℝ) : sumBTree 32 2048 F tA = sumBTree 32 2048 F tB := by
  rw [sumBTree_tA_eq_mid1 F, sumBTree_mid1_eq_mid2 F, sumBTree_mid2_eq_mid3 F, sumBTree_mid3_eq_tB F]

end SquareSite.Upper.Tile4x5
