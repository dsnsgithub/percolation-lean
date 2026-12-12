import SquareSite.Upper.Tile4x5.HistChunk6A
import SquareSite.Upper.Tile4x5.HistChunk6B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_6_in : HistState := histState_6A_in
noncomputable def histState_6_out : HistState := histState_6B_out

theorem histChunk_6_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 274 37 histState_6_in =
      some histState_6_out :=
  stepLeafRange_trans _ _ _ histChunk_6A_ok histChunk_6B_ok

end SquareSite.Upper.Tile4x5
