import SquareSite.Upper.Tile4x5.HistChunk11A
import SquareSite.Upper.Tile4x5.HistChunk11B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_11_in : HistState := histState_11A_in
noncomputable def histState_11_out : HistState := histState_11B_out

theorem histChunk_11_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 488 46 histState_11_in =
      some histState_11_out :=
  stepLeafRange_trans _ _ _ histChunk_11A_ok histChunk_11B_ok

end SquareSite.Upper.Tile4x5
