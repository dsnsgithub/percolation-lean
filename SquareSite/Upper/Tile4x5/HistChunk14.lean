import SquareSite.Upper.Tile4x5.HistChunk14A
import SquareSite.Upper.Tile4x5.HistChunk14B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_14_in : HistState := histState_14A_in
noncomputable def histState_14_out : HistState := histState_14B_out

theorem histChunk_14_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 616 40 histState_14_in =
      some histState_14_out :=
  stepLeafRange_trans _ _ _ histChunk_14A_ok histChunk_14B_ok

end SquareSite.Upper.Tile4x5
