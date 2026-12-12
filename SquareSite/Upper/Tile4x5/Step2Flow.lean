import SquareSite.Upper.Tile4x5.Step2FlowSum
import SquareSite.Upper.Tile4x5.Step2FlowCheckA
import SquareSite.Upper.Tile4x5.Step2FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step2_flow_exists :
    ∃ flowRaw, checkDirectFlow 11 step2_spT step2_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step2_all_ok
    (checkFinalBig_of_parts step2_h_sw_ok
      step2_h_sp0 step2_h_sp1 step2_h_sp2 step2_h_sp3
      step2_h_sm0 step2_h_sm1 step2_h_sm2 step2_h_sm3
      step2_h_b0 step2_h_b1 step2_h_b2 step2_h_b3
      step2_h_b4 step2_h_b5 step2_h_b6 step2_h_b7)

end SquareSite.Upper.Tile4x5
