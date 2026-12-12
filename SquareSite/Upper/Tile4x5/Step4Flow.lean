import SquareSite.Upper.Tile4x5.Step4FlowSum
import SquareSite.Upper.Tile4x5.Step4FlowCheckA
import SquareSite.Upper.Tile4x5.Step4FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step4_flow_exists :
    ∃ flowRaw, checkDirectFlow 15 step4_spT step4_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step4_all_ok
    (checkFinalBig_of_parts step4_h_sw_ok
      step4_h_sp0 step4_h_sp1 step4_h_sp2 step4_h_sp3
      step4_h_sm0 step4_h_sm1 step4_h_sm2 step4_h_sm3
      step4_h_b0 step4_h_b1 step4_h_b2 step4_h_b3
      step4_h_b4 step4_h_b5 step4_h_b6 step4_h_b7)

end SquareSite.Upper.Tile4x5
