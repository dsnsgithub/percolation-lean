module

public import SquareSite.Upper.CertStepM1Data

@[expose] public section

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

open SquareSite.Upper.Block4x4 SquareSite.Upper.OrbitTransport SquareSite.Upper.FieldWeights
open SquareSite.Upper.ChunkedCert SquareSite.Upper.FieldParams06275
open SquareSite.Upper.OrbitsJ SquareSite.Upper.FibersJ SquareSite.Upper.CertStepM1Data

namespace SquareSite.Upper.CertStepM1

private theorem tgt_ok_0 :
    checkTgtBandPacked ARC_MOD_M1 0 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_0 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_1 :
    checkTgtBandPacked ARC_MOD_M1 1 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_1 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_2 :
    checkTgtBandPacked ARC_MOD_M1 2 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_2 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_3 :
    checkTgtBandPacked ARC_MOD_M1 3 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_3 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_4 :
    checkTgtBandPacked ARC_MOD_M1 4 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_4 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_5 :
    checkTgtBandPacked ARC_MOD_M1 5 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_5 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_6 :
    checkTgtBandPacked ARC_MOD_M1 6 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_6 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_7 :
    checkTgtBandPacked ARC_MOD_M1 7 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_7 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_8 :
    checkTgtBandPacked ARC_MOD_M1 8 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_8 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_9 :
    checkTgtBandPacked ARC_MOD_M1 9 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_9 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_10 :
    checkTgtBandPacked ARC_MOD_M1 10 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_10 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_11 :
    checkTgtBandPacked ARC_MOD_M1 11 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_11 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_12 :
    checkTgtBandPacked ARC_MOD_M1 12 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_12 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_13 :
    checkTgtBandPacked ARC_MOD_M1 13 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_13 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_14 :
    checkTgtBandPacked ARC_MOD_M1 14 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_14 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_15 :
    checkTgtBandPacked ARC_MOD_M1 15 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_15 flowChunks = true := by
  decide +kernel
private theorem tgt_ok_16 :
    checkTgtBandPacked ARC_MOD_M1 16 (fieldTgtPacked field_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) fibersJ_16 flowChunks = true := by
  decide +kernel

theorem validCoupling_StepM1 :
    ValidMaskCoupling .J .J (bern16 ((50000001 : ℝ) / (100000000 : ℝ))) (factorWeightTgt (fieldWA field_hm1) (fieldWB field_hm1) (fieldWC field_hm1) (fieldWD field_hm1)) :=
  validMaskCoupling_of_packed_chunked
    (by decide)
    (by decide) (by decide)
    orbitsJ_valid orbitsJ_valid
    fibersJ_valid fibersJ_valid
    (D := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (by norm_num)
    (bern16Packed_eq_bern16Int check_bernSrcM1) (fieldTgtPacked_eq check_hm1_packed 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (bern16Int_tau 50000001 100000000 1) (fieldTgtInt_tau check_hm1 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (bern16Int_sum 50000001 100000000 1 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (fieldTgtInt_sum check_hm1 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by norm_num [D_FIELD]) (by norm_num))
    (bern16Int_eq_bern16 50000001 100000000 1 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (fieldTgtInt_eq_factorWeightTgt field_hm1 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by norm_num [D_FIELD]) (by norm_num))
    (arcMod := ARC_MOD_M1)
    (flowChunks := flowChunks)
    (by decide)
    fibersJ_len_le fibersJ_len_le
    fibersJ_len_512 fibersJ_len_512
    (fun c hc ↦ by
      have hc' : c < 17 := by simpa [fibersJChunks] using hc
      interval_cases c
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_0
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_1
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_2
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_3
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_4
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_5
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_6
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_7
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_8
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_9
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_10
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_11
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_12
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_13
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_14
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_15
      · simp only [fibersJChunks, flowChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact src_ok_16
    )
    (fun b hb ↦ by
      have hb' : b < 17 := by simpa [fibersJChunks] using hb
      interval_cases b
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_0
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_1
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_2
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_3
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_4
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_5
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_6
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_7
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_8
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_9
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_10
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_11
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_12
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_13
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_14
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_15
      · simp only [fibersJChunks, List.getElem_cons_zero, List.getElem_cons_succ]; exact tgt_ok_16
    )

end SquareSite.Upper.CertStepM1
