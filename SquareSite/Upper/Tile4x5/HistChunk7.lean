import SquareSite.Upper.Tile4x5.HistChunk7A
import SquareSite.Upper.Tile4x5.HistChunk7B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_7_in : HistState := histState_7A_in
noncomputable def histState_7_out : HistState := histState_7B_out

theorem histChunk_7_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 311 45 histState_7_in =
      some histState_7_out :=
  stepLeafRange_trans _ _ _ histChunk_7A_ok histChunk_7B_ok

end SquareSite.Upper.Tile4x5
