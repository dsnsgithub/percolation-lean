import SquareSite.Upper.Tile4x5.HistChunk5A
import SquareSite.Upper.Tile4x5.HistChunk5B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_5_in : HistState := histState_5A_in
noncomputable def histState_5_out : HistState := histState_5B_out

theorem histChunk_5_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 225 49 histState_5_in =
      some histState_5_out :=
  stepLeafRange_trans _ _ _ histChunk_5A_ok histChunk_5B_ok

end SquareSite.Upper.Tile4x5
