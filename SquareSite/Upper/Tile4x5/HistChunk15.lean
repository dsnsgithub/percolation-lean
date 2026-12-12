import SquareSite.Upper.Tile4x5.HistChunk15A
import SquareSite.Upper.Tile4x5.HistChunk15B

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

noncomputable def histState_15_in : HistState := histState_15A_in
noncomputable def histState_15_out : HistState := histState_15B_out

theorem histChunk_15_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 656 37 histState_15_in =
      some histState_15_out :=
  stepLeafRange_trans _ _ _ histChunk_15A_ok histChunk_15B_ok

theorem histFinish_ok : finishHist allStepDemands histState_15_out = true := by decide

end SquareSite.Upper.Tile4x5
