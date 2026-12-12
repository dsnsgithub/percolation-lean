import SquareSite.Upper.Tile4x5.HistChunk3A
import SquareSite.Upper.Tile4x5.HistChunk3B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_3_in : HistState := histState_3A_in
noncomputable def histState_3_out : HistState := histState_3B_out

theorem histChunk_3_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 127 50 histState_3_in =
      some histState_3_out :=
  stepLeafRange_trans _ _ _ histChunk_3A_ok histChunk_3B_ok

end SquareSite.Upper.Tile4x5
