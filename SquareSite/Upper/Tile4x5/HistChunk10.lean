import SquareSite.Upper.Tile4x5.HistChunk10A
import SquareSite.Upper.Tile4x5.HistChunk10B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_10_in : HistState := histState_10A_in
noncomputable def histState_10_out : HistState := histState_10B_out

theorem histChunk_10_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 440 48 histState_10_in =
      some histState_10_out :=
  stepLeafRange_trans _ _ _ histChunk_10A_ok histChunk_10B_ok

end SquareSite.Upper.Tile4x5
