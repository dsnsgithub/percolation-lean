import SquareSite.Upper.Tile4x5.Step5FlowSum
import SquareSite.Upper.Tile4x5.Step5FlowCheckA
import SquareSite.Upper.Tile4x5.Step5FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step5_flow_exists :
    ∃ flowRaw, checkDirectFlow 9 step5_spT step5_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step5_all_ok
    (checkFinalBig_of_parts step5_h_sw_ok
      step5_h_sp0 step5_h_sp1 step5_h_sp2 step5_h_sp3
      step5_h_sm0 step5_h_sm1 step5_h_sm2 step5_h_sm3
      step5_h_b0 step5_h_b1 step5_h_b2 step5_h_b3
      step5_h_b4 step5_h_b5 step5_h_b6 step5_h_b7)

end SquareSite.Upper.Tile4x5
