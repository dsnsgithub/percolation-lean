import SquareSite.Upper.Tile4x5FusedHist
import SquareSite.Upper.Tile4x5.AllDemands
import SquareSite.Upper.Tile4x5.Step0Basis
import SquareSite.Upper.Tile4x5.Step1Basis
import SquareSite.Upper.Tile4x5.Step2Basis
import SquareSite.Upper.Tile4x5.Step3Basis
import SquareSite.Upper.Tile4x5.Step4Basis
import SquareSite.Upper.Tile4x5.Step5Basis
import SquareSite.Upper.Tile4x5.Step6Basis
import SquareSite.Upper.Tile4x5.Step7Basis
import SquareSite.Upper.Tile4x5.Step8Basis
import SquareSite.Upper.Tile4x5.Step9Basis
import SquareSite.Upper.Tile4x5.Step0Flow
import SquareSite.Upper.Tile4x5.Step1Flow
import SquareSite.Upper.Tile4x5.Step2Flow
import SquareSite.Upper.Tile4x5.Step3Flow
import SquareSite.Upper.Tile4x5.Step4Flow
import SquareSite.Upper.Tile4x5.Step5Flow
import SquareSite.Upper.Tile4x5.Step6Flow
import SquareSite.Upper.Tile4x5.Step7Flow
import SquareSite.Upper.Tile4x5.Step8Flow
import SquareSite.Upper.Tile4x5.Step9Flow
import SquareSite.Upper.Tile4x5.HistChunk0
import SquareSite.Upper.Tile4x5.HistChunk1
import SquareSite.Upper.Tile4x5.HistChunk2
import SquareSite.Upper.Tile4x5.HistChunk3
import SquareSite.Upper.Tile4x5.HistChunk4
import SquareSite.Upper.Tile4x5.HistChunk5
import SquareSite.Upper.Tile4x5.HistChunk6
import SquareSite.Upper.Tile4x5.HistChunk7
import SquareSite.Upper.Tile4x5.HistChunk8
import SquareSite.Upper.Tile4x5.HistChunk9
import SquareSite.Upper.Tile4x5.HistChunk10
import SquareSite.Upper.Tile4x5.HistChunk11
import SquareSite.Upper.Tile4x5.HistChunk12
import SquareSite.Upper.Tile4x5.HistChunk13
import SquareSite.Upper.Tile4x5.HistChunk14
import SquareSite.Upper.Tile4x5.HistChunk15

namespace SquareSite.Upper.Tile4x5
open SquareSite.Upper.Tile4x5Engine
open SquareSite.Upper.Tile4x5Basis
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5FusedHist

set_option Elab.async false

private theorem histScan_ok :
    stepLeafRange fusedFTrie allStepDemands geomCert.leafRuns 0 geomCert.nActive ⟨false, 0, 0, 0, 0⟩ =
      some histState_15_out :=
  stepLeafRange_trans _ _ _ histChunk_0_ok (stepLeafRange_trans _ _ _ histChunk_1_ok (stepLeafRange_trans _ _ _ histChunk_2_ok (stepLeafRange_trans _ _ _ histChunk_3_ok (stepLeafRange_trans _ _ _ histChunk_4_ok (stepLeafRange_trans _ _ _ histChunk_5_ok (stepLeafRange_trans _ _ _ histChunk_6_ok (stepLeafRange_trans _ _ _ histChunk_7_ok (stepLeafRange_trans _ _ _ histChunk_8_ok (stepLeafRange_trans _ _ _ histChunk_9_ok (stepLeafRange_trans _ _ _ histChunk_10_ok (stepLeafRange_trans _ _ _ histChunk_11_ok (stepLeafRange_trans _ _ _ histChunk_12_ok (stepLeafRange_trans _ _ _ histChunk_13_ok (stepLeafRange_trans _ _ _ histChunk_14_ok (histChunk_15_ok)))))))))))))))

private noncomputable def step0_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step0_st step0_basis step0_sd (Classical.choose step0_flow_exists)
    (by unfold IsStdGrid step0_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step0_basis_ok step0_fused_ok (Classical.choose_spec step0_flow_exists)

private noncomputable def step1_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step1_st step1_basis step1_sd (Classical.choose step1_flow_exists)
    (by unfold IsStdGrid step1_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step1_basis_ok step1_fused_ok (Classical.choose_spec step1_flow_exists)

private noncomputable def step2_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step2_st step2_basis step2_sd (Classical.choose step2_flow_exists)
    (by unfold IsStdGrid step2_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step2_basis_ok step2_fused_ok (Classical.choose_spec step2_flow_exists)

private noncomputable def step3_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step3_st step3_basis step3_sd (Classical.choose step3_flow_exists)
    (by unfold IsStdGrid step3_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step3_basis_ok step3_fused_ok (Classical.choose_spec step3_flow_exists)

private noncomputable def step4_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step4_st step4_basis step4_sd (Classical.choose step4_flow_exists)
    (by unfold IsStdGrid step4_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step4_basis_ok step4_fused_ok (Classical.choose_spec step4_flow_exists)

private noncomputable def step5_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step5_st step5_basis step5_sd (Classical.choose step5_flow_exists)
    (by unfold IsStdGrid step5_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step5_basis_ok step5_fused_ok (Classical.choose_spec step5_flow_exists)

private noncomputable def step6_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step6_st step6_basis step6_sd (Classical.choose step6_flow_exists)
    (by unfold IsStdGrid step6_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step6_basis_ok step6_fused_ok (Classical.choose_spec step6_flow_exists)

private noncomputable def step7_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step7_st step7_basis step7_sd (Classical.choose step7_flow_exists)
    (by unfold IsStdGrid step7_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step7_basis_ok step7_fused_ok (Classical.choose_spec step7_flow_exists)

private noncomputable def step8_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step8_st step8_basis step8_sd (Classical.choose step8_flow_exists)
    (by unfold IsStdGrid step8_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step8_basis_ok step8_fused_ok (Classical.choose_spec step8_flow_exists)

private noncomputable def step9_cert : StepCert4x5Fast geomCert :=
  mkStepCert4x5Fast fusedFTrie_bounds histScan_ok histFinish_ok
    step9_st step9_basis step9_sd (Classical.choose step9_flow_exists)
    (by unfold IsStdGrid step9_st; refine ⟨rfl, rfl, rfl, rfl, by decide⟩)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [allStepDemands]) rfl
    step9_basis_ok step9_fused_ok (Classical.choose_spec step9_flow_exists)

private noncomputable def allStepCerts : Fin 10 → StepCert4x5Fast geomCert
  | ⟨0, _⟩ => step0_cert
  | ⟨1, _⟩ => step1_cert
  | ⟨2, _⟩ => step2_cert
  | ⟨3, _⟩ => step3_cert
  | ⟨4, _⟩ => step4_cert
  | ⟨5, _⟩ => step5_cert
  | ⟨6, _⟩ => step6_cert
  | ⟨7, _⟩ => step7_cert
  | ⟨8, _⟩ => step8_cert
  | ⟨9, _⟩ => step9_cert

theorem threshold_upper_4x5 :
    (criticalProbability : ℝ) ≤ 5999621392 / 10000000000 := by
  let p₀ : unitInterval := ⟨5999621392 / 10000000000, by norm_num, by norm_num⟩
  exact critical_le_of_4x5_fast_cert geomCert p₀ allStepCerts
    (fun k => by fin_cases k <;> rfl)
    (by unfold allStepCerts step0_cert mkStepCert4x5Fast QuadStep4x5.pLo step0_st; norm_num [p₀])
    (by unfold allStepCerts step9_cert mkStepCert4x5Fast QuadStep4x5.pHi step9_st; norm_num)
    (fun k hk => by have : k < 9 := (by omega); interval_cases k <;> rfl)

end SquareSite.Upper.Tile4x5
