import SquareSite.Upper.Tile4x5.Step7FlowSum
import SquareSite.Upper.Tile4x5.Step7FlowCheckA
import SquareSite.Upper.Tile4x5.Step7FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step7_flow_exists :
    ∃ flowRaw, checkDirectFlow 13 step7_spT step7_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step7_all_ok
    (checkFinalBig_of_parts step7_h_sw_ok
      step7_h_sp0 step7_h_sp1 step7_h_sp2 step7_h_sp3
      step7_h_sm0 step7_h_sm1 step7_h_sm2 step7_h_sm3
      step7_h_b0 step7_h_b1 step7_h_b2 step7_h_b3
      step7_h_b4 step7_h_b5 step7_h_b6 step7_h_b7)

end SquareSite.Upper.Tile4x5
