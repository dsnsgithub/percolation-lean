import SquareSite.Upper.Tile4x5.HistChunk1A
import SquareSite.Upper.Tile4x5.HistChunk1B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_1_in : HistState := histState_1A_in
noncomputable def histState_1_out : HistState := histState_1B_out

theorem histChunk_1_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 47 41 histState_1_in =
      some histState_1_out :=
  stepLeafRange_trans _ _ _ histChunk_1A_ok histChunk_1B_ok

end SquareSite.Upper.Tile4x5
