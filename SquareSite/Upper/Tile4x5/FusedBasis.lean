import SquareSite.Upper.Tile4x5.FusedBasis0
import SquareSite.Upper.Tile4x5.FusedBasis1
import SquareSite.Upper.Tile4x5.FusedBasis2

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

def fusedFTrie : FTrie := .mk ft_n0 ft_n1 ft_n2 ft_n3 ft_n4 ft_n5 ft_n6 ft_n7 ft_n8 ft_n9 ft_n10 ft_n11 ft_n12 ft_n13 ft_n14 ft_n15 ft_n16 ft_n17 ft_n18 ft_n19 ft_n20

theorem fusedFTrie_bounds : checkFusedBounds fusedFTrie = true := by
  decide

end SquareSite.Upper.Tile4x5
