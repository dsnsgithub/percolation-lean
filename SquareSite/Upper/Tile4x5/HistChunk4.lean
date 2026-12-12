import SquareSite.Upper.Tile4x5.HistChunk4A
import SquareSite.Upper.Tile4x5.HistChunk4B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_4_in : HistState := histState_4A_in
noncomputable def histState_4_out : HistState := histState_4B_out

theorem histChunk_4_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 177 48 histState_4_in =
      some histState_4_out :=
  stepLeafRange_trans _ _ _ histChunk_4A_ok histChunk_4B_ok

end SquareSite.Upper.Tile4x5
