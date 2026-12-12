import SquareSite.Upper.Tile4x5BigFinal
import SquareSite.Upper.Tile4x5.Step8Demands
import SquareSite.Upper.Tile4x5.Step8FlowSum

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5PackedFlow
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

theorem step8_h_sw_ok : ((0 < 7) && (step8_sw_all < (1 <<< 448)) && (step8_sw_all &&& guardMask 54 10 7 == 0)) = true := by decide
theorem step8_h_sp0 : checkOuterQuad (guardMask 54 10 7) (1 <<< 448) step8_spT 0 = true := by decide
theorem step8_h_sp1 : checkOuterQuad (guardMask 54 10 7) (1 <<< 448) step8_spT 1 = true := by decide
theorem step8_h_sp2 : checkOuterQuad (guardMask 54 10 7) (1 <<< 448) step8_spT 2 = true := by decide
theorem step8_h_sp3 : checkOuterQuad (guardMask 54 10 7) (1 <<< 448) step8_spT 3 = true := by decide
theorem step8_h_b0 : checkBucketsRange 7 448 step8_spT step8_smT step8_ot_all step8_it_all 0 25 = true := by decide
theorem step8_h_b1 : checkBucketsRange 7 448 step8_spT step8_smT step8_ot_all step8_it_all 25 25 = true := by decide
theorem step8_h_b2 : checkBucketsRange 7 448 step8_spT step8_smT step8_ot_all step8_it_all 50 25 = true := by decide
theorem step8_h_b3 : checkBucketsRange 7 448 step8_spT step8_smT step8_ot_all step8_it_all 75 25 = true := by decide

end SquareSite.Upper.Tile4x5
