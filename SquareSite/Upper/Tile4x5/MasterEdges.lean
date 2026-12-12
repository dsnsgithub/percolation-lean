import SquareSite.Upper.Tile4x5.MasterEdges0
import SquareSite.Upper.Tile4x5.MasterEdges1
import SquareSite.Upper.Tile4x5.MasterEdges2
import SquareSite.Upper.Tile4x5.MasterEdges3
import SquareSite.Upper.Tile4x5.MasterEdges4
import SquareSite.Upper.Tile4x5.MasterEdges5
import SquareSite.Upper.Tile4x5.MasterEdges6
import SquareSite.Upper.Tile4x5.MasterEdges7
import SquareSite.Upper.Tile4x5.MasterEdges8
import SquareSite.Upper.Tile4x5.MasterEdges9
import SquareSite.Upper.Tile4x5.MasterEdges10
import SquareSite.Upper.Tile4x5.MasterEdges11
import SquareSite.Upper.Tile4x5.MasterEdges12
import SquareSite.Upper.Tile4x5.MasterEdges13
import SquareSite.Upper.Tile4x5.MasterEdges14
import SquareSite.Upper.Tile4x5.MasterEdges15

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileMaster

def masterRawAll : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  masterRaw_0 ++ masterRaw_1 ++ masterRaw_2 ++ masterRaw_3 ++ masterRaw_4 ++ masterRaw_5 ++ masterRaw_6 ++ masterRaw_7 ++ masterRaw_8 ++ masterRaw_9 ++ masterRaw_10 ++ masterRaw_11 ++ masterRaw_12 ++ masterRaw_13 ++ masterRaw_14 ++ masterRaw_15

theorem masterRawAll_valid :
    ∀ blk ∈ unpackMasterBlocks masterRawAll, ∀ e ∈ blk.2.2,
      ∀ (g : TileCfg 4 5 → ℝ), (∀ τ, 0 ≤ g τ) →
        orbitVal 4 5 g (BTree.get 16 orbCodeTree (256 * blk.1 + e.1)) ≤
        orbitVal 4 5 g (BTree.get 16 orbCodeTree (256 * blk.2.1 + e.2)) := by
  intro blk hblk e he g hg0
  unfold masterRawAll unpackMasterBlocks at hblk
  simp only [List.map_append, List.mem_append] at hblk
  rcases hblk with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact masterRaw_0_valid blk h e he g hg0
  · exact masterRaw_1_valid blk h e he g hg0
  · exact masterRaw_2_valid blk h e he g hg0
  · exact masterRaw_3_valid blk h e he g hg0
  · exact masterRaw_4_valid blk h e he g hg0
  · exact masterRaw_5_valid blk h e he g hg0
  · exact masterRaw_6_valid blk h e he g hg0
  · exact masterRaw_7_valid blk h e he g hg0
  · exact masterRaw_8_valid blk h e he g hg0
  · exact masterRaw_9_valid blk h e he g hg0
  · exact masterRaw_10_valid blk h e he g hg0
  · exact masterRaw_11_valid blk h e he g hg0
  · exact masterRaw_12_valid blk h e he g hg0
  · exact masterRaw_13_valid blk h e he g hg0
  · exact masterRaw_14_valid blk h e he g hg0
  · exact masterRaw_15_valid blk h e he g hg0

end SquareSite.Upper.Tile4x5
