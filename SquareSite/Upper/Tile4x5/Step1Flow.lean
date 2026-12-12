import SquareSite.Upper.Tile4x5.Step1FlowSum
import SquareSite.Upper.Tile4x5.Step1FlowCheckA
import SquareSite.Upper.Tile4x5.Step1FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step1_flow_exists :
    ∃ flowRaw, checkDirectFlow 9 step1_spT step1_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step1_all_ok
    (checkFinalBig_of_parts step1_h_sw_ok
      step1_h_sp0 step1_h_sp1 step1_h_sp2 step1_h_sp3
      step1_h_sm0 step1_h_sm1 step1_h_sm2 step1_h_sm3
      step1_h_b0 step1_h_b1 step1_h_b2 step1_h_b3
      step1_h_b4 step1_h_b5 step1_h_b6 step1_h_b7)

end SquareSite.Upper.Tile4x5
