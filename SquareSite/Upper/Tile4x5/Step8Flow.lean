import SquareSite.Upper.Tile4x5.Step8FlowSum
import SquareSite.Upper.Tile4x5.Step8FlowCheckA
import SquareSite.Upper.Tile4x5.Step8FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step8_flow_exists :
    ∃ flowRaw, checkDirectFlow 7 step8_spT step8_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step8_all_ok
    (checkFinalBig_of_parts step8_h_sw_ok
      step8_h_sp0 step8_h_sp1 step8_h_sp2 step8_h_sp3
      step8_h_sm0 step8_h_sm1 step8_h_sm2 step8_h_sm3
      step8_h_b0 step8_h_b1 step8_h_b2 step8_h_b3
      step8_h_b4 step8_h_b5 step8_h_b6 step8_h_b7)

end SquareSite.Upper.Tile4x5
