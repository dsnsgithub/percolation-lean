import SquareSite.Upper.Tile4x5.Step3FlowSum
import SquareSite.Upper.Tile4x5.Step3FlowCheckA
import SquareSite.Upper.Tile4x5.Step3FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step3_flow_exists :
    ∃ flowRaw, checkDirectFlow 9 step3_spT step3_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step3_all_ok
    (checkFinalBig_of_parts step3_h_sw_ok
      step3_h_sp0 step3_h_sp1 step3_h_sp2 step3_h_sp3
      step3_h_sm0 step3_h_sm1 step3_h_sm2 step3_h_sm3
      step3_h_b0 step3_h_b1 step3_h_b2 step3_h_b3
      step3_h_b4 step3_h_b5 step3_h_b6 step3_h_b7)

end SquareSite.Upper.Tile4x5
