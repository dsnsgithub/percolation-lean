import SquareSite.Upper.Tile4x5.HistChunk9A
import SquareSite.Upper.Tile4x5.HistChunk9B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_9_in : HistState := histState_9A_in
noncomputable def histState_9_out : HistState := histState_9B_out

theorem histChunk_9_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 400 40 histState_9_in =
      some histState_9_out :=
  stepLeafRange_trans _ _ _ histChunk_9A_ok histChunk_9B_ok

end SquareSite.Upper.Tile4x5
