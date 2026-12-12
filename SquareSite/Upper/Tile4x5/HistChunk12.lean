import SquareSite.Upper.Tile4x5.HistChunk12A
import SquareSite.Upper.Tile4x5.HistChunk12B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_12_in : HistState := histState_12A_in
noncomputable def histState_12_out : HistState := histState_12B_out

theorem histChunk_12_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 534 39 histState_12_in =
      some histState_12_out :=
  stepLeafRange_trans _ _ _ histChunk_12A_ok histChunk_12B_ok

end SquareSite.Upper.Tile4x5
