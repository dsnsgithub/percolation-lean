import SquareSite.Upper.Tile4x5BigFinal
import SquareSite.Upper.Tile4x5.Step2Demands
import SquareSite.Upper.Tile4x5.Step2FlowSum

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5PackedFlow
open SquareSite.Upper.Tile4x5BigFlow
open SquareSite.Upper.Tile4x5BigFinal

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

theorem step2_h_sw_ok : ((0 < 11) && (step2_sw_all < (1 <<< 704)) && (step2_sw_all &&& guardMask 54 10 11 == 0)) = true := by decide
theorem step2_h_sp0 : checkOuterQuad (guardMask 54 10 11) (1 <<< 704) step2_spT 0 = true := by decide
theorem step2_h_sp1 : checkOuterQuad (guardMask 54 10 11) (1 <<< 704) step2_spT 1 = true := by decide
theorem step2_h_sp2 : checkOuterQuad (guardMask 54 10 11) (1 <<< 704) step2_spT 2 = true := by decide
theorem step2_h_sp3 : checkOuterQuad (guardMask 54 10 11) (1 <<< 704) step2_spT 3 = true := by decide
theorem step2_h_b0 : checkBucketsRange 11 704 step2_spT step2_smT step2_ot_all step2_it_all 0 25 = true := by decide
theorem step2_h_b1 : checkBucketsRange 11 704 step2_spT step2_smT step2_ot_all step2_it_all 25 25 = true := by decide
theorem step2_h_b2 : checkBucketsRange 11 704 step2_spT step2_smT step2_ot_all step2_it_all 50 25 = true := by decide
theorem step2_h_b3 : checkBucketsRange 11 704 step2_spT step2_smT step2_ot_all step2_it_all 75 25 = true := by decide

end SquareSite.Upper.Tile4x5
