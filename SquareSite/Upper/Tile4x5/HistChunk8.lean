import SquareSite.Upper.Tile4x5.HistChunk8A
import SquareSite.Upper.Tile4x5.HistChunk8B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_8_in : HistState := histState_8A_in
noncomputable def histState_8_out : HistState := histState_8B_out

theorem histChunk_8_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 356 44 histState_8_in =
      some histState_8_out :=
  stepLeafRange_trans _ _ _ histChunk_8A_ok histChunk_8B_ok

end SquareSite.Upper.Tile4x5
