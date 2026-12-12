import SquareSite.Upper.Tile4x5.HistChunk0A
import SquareSite.Upper.Tile4x5.HistChunk0B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_0_in : HistState := histState_0A_in
noncomputable def histState_0_out : HistState := histState_0B_out

theorem histChunk_0_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 0 47 histState_0_in =
      some histState_0_out :=
  stepLeafRange_trans _ _ _ histChunk_0A_ok histChunk_0B_ok

end SquareSite.Upper.Tile4x5
