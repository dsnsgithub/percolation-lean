import SquareSite.Upper.Tile4x5BigFinal
import SquareSite.Upper.Tile4x5.Step1Demands
import SquareSite.Upper.Tile4x5.Step1FlowSum

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5PackedFlow
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

theorem step1_h_sm0 : checkOuterQuad (guardMask 54 10 9) (1 <<< 576) step1_smT 0 = true := by decide
theorem step1_h_sm1 : checkOuterQuad (guardMask 54 10 9) (1 <<< 576) step1_smT 1 = true := by decide
theorem step1_h_sm2 : checkOuterQuad (guardMask 54 10 9) (1 <<< 576) step1_smT 2 = true := by decide
theorem step1_h_sm3 : checkOuterQuad (guardMask 54 10 9) (1 <<< 576) step1_smT 3 = true := by decide
theorem step1_h_b4 : checkBucketsRange 9 576 step1_spT step1_smT step1_ot_all step1_it_all 100 25 = true := by decide
theorem step1_h_b5 : checkBucketsRange 9 576 step1_spT step1_smT step1_ot_all step1_it_all 125 25 = true := by decide
theorem step1_h_b6 : checkBucketsRange 9 576 step1_spT step1_smT step1_ot_all step1_it_all 150 25 = true := by decide
theorem step1_h_b7 : checkBucketsRange 9 576 step1_spT step1_smT step1_ot_all step1_it_all 175 27 = true := by decide

end SquareSite.Upper.Tile4x5
