import SquareSite.Upper.Tile4x5.HistChunk13A
import SquareSite.Upper.Tile4x5.HistChunk13B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_13_in : HistState := histState_13A_in
noncomputable def histState_13_out : HistState := histState_13B_out

theorem histChunk_13_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 573 43 histState_13_in =
      some histState_13_out :=
  stepLeafRange_trans _ _ _ histChunk_13A_ok histChunk_13B_ok

end SquareSite.Upper.Tile4x5
