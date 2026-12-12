import SquareSite.Upper.Tile4x5.Step6FlowSum
import SquareSite.Upper.Tile4x5.Step6FlowCheckA
import SquareSite.Upper.Tile4x5.Step6FlowCheckB

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

theorem step6_flow_exists :
    ∃ flowRaw, checkDirectFlow 7 step6_spT step6_smT masterRawAll flowRaw = true :=
  checkDirectFlow_of_BigBlockOK step6_all_ok
    (checkFinalBig_of_parts step6_h_sw_ok
      step6_h_sp0 step6_h_sp1 step6_h_sp2 step6_h_sp3
      step6_h_sm0 step6_h_sm1 step6_h_sm2 step6_h_sm3
      step6_h_b0 step6_h_b1 step6_h_b2 step6_h_b3
      step6_h_b4 step6_h_b5 step6_h_b6 step6_h_b7)

end SquareSite.Upper.Tile4x5
