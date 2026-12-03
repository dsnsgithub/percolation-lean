module

public import SquareSite.Upper.CertStepM1
public import SquareSite.Upper.CertStep0
public import SquareSite.Upper.CertStep1
public import SquareSite.Upper.CertStep2
public import SquareSite.Upper.CertStep3
public import SquareSite.Upper.CertStep4
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Six-Step 4×4 Correlated-Field Substitution Upper Bound `p_c(S) ≤ 251 / 400 = 0.6275`

Assembles the six kernel-verified `{1, τ}`-orbit integer transports on uniformly shifted
4×4 tilings `T_r = (r - 1, r - 1) + 4ℤ² + {0, 1, 2, 3}²` (`r = -1, 0, 1, 2, 3, 4`):
  `J(50000001/10^8) → J(μ_{-1}) → J(μ_0) → H(μ_1) → S(μ_2) → S(μ_3) → S(251/400)`.

Combined with `jTheta_pos_of_gt_half` (`p_c(J) ≤ 1/2`), this proves
`(criticalProbability : ℝ) ≤ 251 / 400 = 0.6275`.
-/

@[expose] public section

open SquareSite.Upper.Block4x4 SquareSite.Upper.FieldWeights
open SquareSite.Upper.FieldParams06275
open SquareSite.Upper.CertStepM1 SquareSite.Upper.CertStep0 SquareSite.Upper.CertStep1
open SquareSite.Upper.CertStep2 SquareSite.Upper.CertStep3 SquareSite.Upper.CertStep4

namespace SquareSite.Upper.Substitution4x4

private theorem shift_compat_field (sh : Site) {f : Field4Int} (hf : checkField4Int f = true) :
    tileFieldMeasure sh (factorWeightTgt (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f)) =
      tileFieldMeasure (sh.1 + 1, sh.2 + 1)
        (factorWeightSrc (fieldWA f) (fieldWB f) (fieldWC f) (fieldWD f)) := by
  have ⟨hAnn, hAs, hBnn, hBs, hCnn, hCs, hDnn, hDs, _, _⟩ := field4Int_valid hf
  exact tileFieldMeasure_shift_compat sh _ _ _ _ hAnn hAs hBnn hBs hCnn hCs hDnn hDs

/-- **Six-step 4×4 correlated-field substitution upper bound**:
`p_c(S) ≤ 251 / 400 = 0.6275`. -/
theorem threshold_upper_substitution4x4 :
    (criticalProbability : ℝ) ≤ 251 / 400 := by
  let PI : unitInterval := ⟨50000001 / 100000000, by norm_num, by norm_num⟩
  let uI : unitInterval := ⟨251 / 400, by norm_num, by norm_num⟩
  have hposJ : 0 < jTheta PI := jTheta_pos_of_gt_half PI (by norm_num [PI])
  have h0 : jTheta PI ≤ (tileFieldMeasure (-2, -2) (bern16 (50000001 / 100000000 : ℝ))).real
      {o | anyInf jNeighbors o} := by
    have hEq := tileFieldMeasure_bern16 (-2, -2) PI
    simpa [PI, hEq] using jTheta_le_anyInf PI
  -- Step -1: J(P) → J(hm1) on T_{-1} = (-2, -2)
  have hstep_m1 := block4x4_substitution_le (stepCompat_J_J (-2, -2) (by omega)) validCoupling_StepM1
  -- Compatibility hm1: T_{-1} = (-2, -2) → T_0 = (-1, -1)
  have hcompat_m1 := shift_compat_field (-2, -2) check_hm1
  -- Step 0: J(hm1) → J(h0) on T_0 = (-1, -1)
  have hstep_0 := block4x4_substitution_le (stepCompat_J_J (-1, -1) (by omega)) validCoupling_Step0
  -- Compatibility h0: T_0 = (-1, -1) → T_1 = (0, 0)
  have hcompat_0 := shift_compat_field (-1, -1) check_h0
  -- Step 1: J(h0) → H(h1) on T_1 = (0, 0)
  have hstep_1 := block4x4_substitution_le stepCompat_J_H1 validCoupling_Step1
  -- Compatibility h1: T_1 = (0, 0) → T_2 = (1, 1)
  have hcompat_1 := shift_compat_field (0, 0) check_h1
  -- Step 2: H(h1) → S(h2) on T_2 = (1, 1)
  have hstep_2 := block4x4_substitution_le stepCompat_H2_S validCoupling_Step2
  -- Compatibility h2: T_2 = (1, 1) → T_3 = (2, 2)
  have hcompat_2 := shift_compat_field (1, 1) check_h2
  -- Step 3: S(h2) → S(h3) on T_3 = (2, 2)
  have hstep_3 := block4x4_substitution_le (stepCompat_S_S (2, 2)) validCoupling_Step3
  -- Compatibility h3: T_3 = (2, 2) → T_4 = (3, 3)
  have hcompat_3 := shift_compat_field (2, 2) check_h3
  -- Step 4: S(h3) → S(251/400) on T_4 = (3, 3)
  have hstep_4 := block4x4_substitution_le (stepCompat_S_S (3, 3)) validCoupling_Step4
  -- Chain all six steps
  have hchain : jTheta PI ≤ (tileFieldMeasure (3, 3) (bern16 (251 / 400 : ℝ))).real
      {o | anyInf neighbors o} := by
    calc jTheta PI
        ≤ (tileFieldMeasure (-2, -2) (bern16 (50000001 / 100000000 : ℝ))).real
            {o | anyInf jNeighbors o} := h0
      _ ≤ (tileFieldMeasure (-2, -2) (factorWeightTgt (fieldWA field_hm1) (fieldWB field_hm1)
            (fieldWC field_hm1) (fieldWD field_hm1))).real {o | anyInf jNeighbors o} := hstep_m1
      _ = (tileFieldMeasure (-1, -1) (factorWeightSrc (fieldWA field_hm1) (fieldWB field_hm1)
            (fieldWC field_hm1) (fieldWD field_hm1))).real {o | anyInf jNeighbors o} := by
            rw [hcompat_m1]; norm_num
      _ ≤ (tileFieldMeasure (-1, -1) (factorWeightTgt (fieldWA field_h0) (fieldWB field_h0)
            (fieldWC field_h0) (fieldWD field_h0))).real {o | anyInf jNeighbors o} := hstep_0
      _ = (tileFieldMeasure (0, 0) (factorWeightSrc (fieldWA field_h0) (fieldWB field_h0)
            (fieldWC field_h0) (fieldWD field_h0))).real {o | anyInf jNeighbors o} := by
            rw [hcompat_0]; norm_num
      _ ≤ (tileFieldMeasure (0, 0) (factorWeightTgt (fieldWA field_h1) (fieldWB field_h1)
            (fieldWC field_h1) (fieldWD field_h1))).real {o | anyInf hNeighbors o} := hstep_1
      _ = (tileFieldMeasure (1, 1) (factorWeightSrc (fieldWA field_h1) (fieldWB field_h1)
            (fieldWC field_h1) (fieldWD field_h1))).real {o | anyInf hNeighbors o} := by
            rw [hcompat_1]; norm_num
      _ ≤ (tileFieldMeasure (1, 1) (factorWeightTgt (fieldWA field_h2) (fieldWB field_h2)
            (fieldWC field_h2) (fieldWD field_h2))).real {o | anyInf neighbors o} := hstep_2
      _ = (tileFieldMeasure (2, 2) (factorWeightSrc (fieldWA field_h2) (fieldWB field_h2)
            (fieldWC field_h2) (fieldWD field_h2))).real {o | anyInf neighbors o} := by
            rw [hcompat_2]; norm_num
      _ ≤ (tileFieldMeasure (2, 2) (factorWeightTgt (fieldWA field_h3) (fieldWB field_h3)
            (fieldWC field_h3) (fieldWD field_h3))).real {o | anyInf neighbors o} := hstep_3
      _ = (tileFieldMeasure (3, 3) (factorWeightSrc (fieldWA field_h3) (fieldWB field_h3)
            (fieldWC field_h3) (fieldWD field_h3))).real {o | anyInf neighbors o} := by
            rw [hcompat_3]; norm_num
      _ ≤ (tileFieldMeasure (3, 3) (bern16 (251 / 400 : ℝ))).real {o | anyInf neighbors o} := hstep_4
  have hpos_any : 0 < (marks.map (occupiedAt uI)).real {o | anyInf neighbors o} := by
    have hEq := tileFieldMeasure_bern16 (3, 3) uI
    rw [← hEq]
    exact lt_of_lt_of_le hposJ (by simpa [uI] using hchain)
  have hposS : 0 < theta uI := theta_pos_of_anyInf_pos uI hpos_any
  have hle : criticalProbability ≤ uI := sInf_le hposS
  exact Subtype.coe_le_coe.mpr hle

end SquareSite.Upper.Substitution4x4
