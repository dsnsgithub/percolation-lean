import SquareSite.Upper.Tile4x5.Step9FlowSum
import SquareSite.Upper.Tile4x5.Step9FlowCheckA
import SquareSite.Upper.Tile4x5.Step9FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step9_flow_exists :
    ∃ flowRaw, checkDirectFlow 7 step9_spT step9_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step9_all_ok
    (checkFinalBig_of_parts step9_h_sw_ok
      step9_h_sp0 step9_h_sp1 step9_h_sp2 step9_h_sp3
      step9_h_sm0 step9_h_sm1 step9_h_sm2 step9_h_sm3
      step9_h_b0 step9_h_b1 step9_h_b2 step9_h_b3
      step9_h_b4 step9_h_b5 step9_h_b6 step9_h_b7)

end SquareSite.Upper.Tile4x5
