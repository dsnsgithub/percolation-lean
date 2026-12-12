import SquareSite.Upper.Tile4x5.HistChunk2A
import SquareSite.Upper.Tile4x5.HistChunk2B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_2_in : HistState := histState_2A_in
noncomputable def histState_2_out : HistState := histState_2B_out

theorem histChunk_2_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 88 39 histState_2_in =
      some histState_2_out :=
  stepLeafRange_trans _ _ _ histChunk_2A_ok histChunk_2B_ok

end SquareSite.Upper.Tile4x5
