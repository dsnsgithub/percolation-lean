import SquareSite.Upper.Tile4x5.Step0Demands
import SquareSite.Upper.Tile4x5.Step1Demands
import SquareSite.Upper.Tile4x5.Step2Demands
import SquareSite.Upper.Tile4x5.Step3Demands
import SquareSite.Upper.Tile4x5.Step4Demands
import SquareSite.Upper.Tile4x5.Step5Demands
import SquareSite.Upper.Tile4x5.Step6Demands
import SquareSite.Upper.Tile4x5.Step7Demands
import SquareSite.Upper.Tile4x5.Step8Demands
import SquareSite.Upper.Tile4x5.Step9Demands

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5FusedHist

noncomputable def allStepDemands : List StepDemandInfo :=
  [step0_sd, step1_sd, step2_sd, step3_sd, step4_sd, step5_sd, step6_sd, step7_sd, step8_sd, step9_sd]

end SquareSite.Upper.Tile4x5
