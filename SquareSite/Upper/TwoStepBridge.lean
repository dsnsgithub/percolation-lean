module

public import SquareSite.Core.Base
public import SquareSite.Core.Bernoulli
public import SquareSite.Upper.TwoStepCert
import Mathlib.Tactic

/-! ### Lifted `ℝ` domination theorems for `u₀ = 1241 / 2000 = 0.6205` -/

@[expose] public section

open scoped BigOperators unitInterval

namespace SquareSite.Upper.TwoStepBridge

open TwoStepCert

/-- Certified upper bound `u₀ = 1241 / 2000 = 0.6205` as a real number. -/
noncomputable def u0 : ℝ := (u0Q : ℝ)

noncomputable def u0I : unitInterval :=
  ⟨u0, by unfold u0 u0Q; norm_num, by unfold u0 u0Q; norm_num⟩

theorem q0Q_cast : (q0Q : ℝ) = 1 - u0 := by
  unfold u0 q0Q; push_cast; ring

theorem u0_eq : u0 = 6205 / 10000 := by
  unfold u0 u0Q; norm_num

theorem dom4_of_flow (flow : Fin 16 → Fin 16 → ℚ) (P Q : Fin 16 → ℚ)
    (hnn : ∀ x y, 0 ≤ flow x y)
    (hsup : ∀ x y, flow x y ≠ 0 → bitSub y x = true)
    (hout : ∀ x, ∑ y : Fin 16, flow x y = P x)
    (hin : ∀ y, ∑ x : Fin 16, flow x y = Q y)
    (g h : Fin 16 → ℝ) (hle : ∀ x y, bitSub y x = true → g y ≤ h x) :
    ∑ y : Fin 16, (Q y : ℝ) * g y ≤ ∑ x : Fin 16, (P x : ℝ) * h x := by
  have hL : ∑ y : Fin 16, (Q y : ℝ) * g y =
      ∑ x : Fin 16, ∑ y : Fin 16, (flow x y : ℝ) * g y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← hin y, Rat.cast_sum, Finset.sum_mul]
  have hR : ∑ x : Fin 16, (P x : ℝ) * h x =
      ∑ x : Fin 16, ∑ y : Fin 16, (flow x y : ℝ) * h x := by
    apply Finset.sum_congr rfl; intro x _
    rw [← hout x, Rat.cast_sum, Finset.sum_mul]
  rw [hL, hR]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hf : flow x y = 0
  · simp [hf]
  · exact mul_le_mul_of_nonneg_left (hle x y (hsup x y hf)) (Rat.cast_nonneg.mpr (hnn x y))

theorem dom4_d0 (g h : Fin 16 → ℝ) (hle : ∀ x y, bitSub y x = true → g y ≤ h x) :
    ∑ y : Fin 16, (targetQ 4 y : ℝ) * g y ≤ ∑ x : Fin 16, (reachP4 0 x : ℝ) * h x :=
  dom4_of_flow flow4_d0 (reachP4 0) (targetQ 4)
    flow4_d0_valid.1 flow4_d0_valid.2.1 flow4_d0_valid.2.2.1 flow4_d0_valid.2.2.2 g h hle

theorem dom4_d1 (g h : Fin 16 → ℝ) (hle : ∀ x y, bitSub y x = true → g y ≤ h x) :
    ∑ y : Fin 16, (targetQ 4 y : ℝ) * g y ≤ ∑ x : Fin 16, (reachP4 1 x : ℝ) * h x :=
  dom4_of_flow flow4_d1 (reachP4 1) (targetQ 4)
    flow4_d1_valid.1 flow4_d1_valid.2.1 flow4_d1_valid.2.2.1 flow4_d1_valid.2.2.2 g h hle

theorem dom4_d2 (g h : Fin 16 → ℝ) (hle : ∀ x y, bitSub y x = true → g y ≤ h x) :
    ∑ y : Fin 16, (targetQ 4 y : ℝ) * g y ≤ ∑ x : Fin 16, (reachP4 2 x : ℝ) * h x :=
  dom4_of_flow flow4_d2 (reachP4 2) (targetQ 4)
    flow4_d2_valid.1 flow4_d2_valid.2.1 flow4_d2_valid.2.2.1 flow4_d2_valid.2.2.2 g h hle

private theorem bucket_dom {nP nZ : ℕ}
    (fe : Fin nP → Fin nZ → Fin nP → Fin nZ → ℚ)
    (Pv : Fin nZ → ℚ) (pe : Fin 32 → ℚ) (proj : Fin 32 → Fin nP)
    (unproj : Fin nP → Fin 32) (qkeep : Fin nP → ℚ) (Qv : Fin nZ → ℚ)
    (hnn : ∀ xp zs yp z, 0 ≤ fe xp zs yp z)
    (hsup : ∀ xp zs yp z, fe xp zs yp z ≠ 0 → bitSub yp xp = true ∧ bitSub z zs = true)
    (hout : ∀ xp zs, ∑ yp : Fin nP, ∑ z : Fin nZ, fe xp zs yp z =
      Pv zs * ∑ x : Fin 32, if proj x = xp then pe x else 0)
    (hin : ∀ yp z, ∑ xp : Fin nP, ∑ zs : Fin nZ, fe xp zs yp z =
      if z.1 = 0 then qkeep yp else targetQ 5 (unproj yp) * Qv z)
    (g h : Fin nP → Fin nZ → ℝ)
    (hle : ∀ xp zs yp z, bitSub yp xp = true → bitSub z zs = true → g yp z ≤ h xp zs) :
    (∑ yp : Fin nP, ∑ z : Fin nZ,
      (if z.1 = 0 then (qkeep yp : ℝ) else (targetQ 5 (unproj yp) : ℝ) * (Qv z : ℝ)) * g yp z) ≤
    ∑ x : Fin 32, (pe x : ℝ) * ∑ zs : Fin nZ, (Pv zs : ℝ) * h (proj x) zs := by
  have hL' :
      (∑ yp : Fin nP, ∑ z : Fin nZ,
        (if z.1 = 0 then (qkeep yp : ℝ) else (targetQ 5 (unproj yp) : ℝ) * (Qv z : ℝ)) * g yp z) =
      ∑ xp : Fin nP, ∑ zs : Fin nZ, ∑ yp : Fin nP, ∑ z : Fin nZ, (fe xp zs yp z : ℝ) * g yp z := by
    have h1 : ∀ yp : Fin nP, ∀ z : Fin nZ,
        (if z.1 = 0 then (qkeep yp : ℝ) else (targetQ 5 (unproj yp) : ℝ) * (Qv z : ℝ)) * g yp z =
        ∑ xp : Fin nP, ∑ zs : Fin nZ, (fe xp zs yp z : ℝ) * g yp z := by
      intro yp z
      have := congrArg (Rat.cast (K := ℝ)) (hin yp z)
      simp only [Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)), Rat.cast_mul] at this
      rw [← this, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro xp _; rw [Finset.sum_mul]
    simp_rw [h1]
    calc ∑ yp : Fin nP, ∑ z : Fin nZ, ∑ xp : Fin nP, ∑ zs : Fin nZ, (fe xp zs yp z : ℝ) * g yp z
        = ∑ yp : Fin nP, ∑ xp : Fin nP, ∑ z : Fin nZ, ∑ zs : Fin nZ, (fe xp zs yp z : ℝ) * g yp z := by
          apply Finset.sum_congr rfl; intro yp _; rw [Finset.sum_comm]
      _ = ∑ xp : Fin nP, ∑ yp : Fin nP, ∑ z : Fin nZ, ∑ zs : Fin nZ, (fe xp zs yp z : ℝ) * g yp z := by
          rw [Finset.sum_comm]
      _ = ∑ xp : Fin nP, ∑ yp : Fin nP, ∑ zs : Fin nZ, ∑ z : Fin nZ, (fe xp zs yp z : ℝ) * g yp z := by
          apply Finset.sum_congr rfl; intro xp _; apply Finset.sum_congr rfl; intro yp _; rw [Finset.sum_comm]
      _ = ∑ xp : Fin nP, ∑ zs : Fin nZ, ∑ yp : Fin nP, ∑ z : Fin nZ, (fe xp zs yp z : ℝ) * g yp z := by
          apply Finset.sum_congr rfl; intro xp _; rw [Finset.sum_comm]
  have hR :
      (∑ x : Fin 32, (pe x : ℝ) * ∑ zs : Fin nZ, (Pv zs : ℝ) * h (proj x) zs) =
      ∑ xp : Fin nP, ∑ zs : Fin nZ, ∑ yp : Fin nP, ∑ z : Fin nZ, (fe xp zs yp z : ℝ) * h xp zs := by
    have hgroup :
        (∑ x : Fin 32, (pe x : ℝ) * ∑ zs : Fin nZ, (Pv zs : ℝ) * h (proj x) zs) =
        ∑ xp : Fin nP, ∑ zs : Fin nZ,
          ((Pv zs : ℝ) * ∑ x : Fin 32, if proj x = xp then (pe x : ℝ) else 0) * h xp zs := by
      calc (∑ x : Fin 32, (pe x : ℝ) * ∑ zs : Fin nZ, (Pv zs : ℝ) * h (proj x) zs)
          = ∑ x : Fin 32, ∑ xp : Fin nP,
              if proj x = xp then (pe x : ℝ) * ∑ zs : Fin nZ, (Pv zs : ℝ) * h xp zs else 0 := by
            apply Finset.sum_congr rfl; intro x _; simp
        _ = ∑ xp : Fin nP, ∑ x : Fin 32,
              if proj x = xp then (pe x : ℝ) * ∑ zs : Fin nZ, (Pv zs : ℝ) * h xp zs else 0 := by
            rw [Finset.sum_comm]
        _ = ∑ xp : Fin nP, (∑ x : Fin 32, if proj x = xp then (pe x : ℝ) else 0) *
              ∑ zs : Fin nZ, (Pv zs : ℝ) * h xp zs := by
            apply Finset.sum_congr rfl; intro xp _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _
            split_ifs <;> ring
        _ = ∑ xp : Fin nP, ∑ zs : Fin nZ,
              ((Pv zs : ℝ) * ∑ x : Fin 32, if proj x = xp then (pe x : ℝ) else 0) * h xp zs := by
            apply Finset.sum_congr rfl; intro xp _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro zs _; ring
    rw [hgroup]
    apply Finset.sum_congr rfl; intro xp _
    apply Finset.sum_congr rfl; intro zs _
    have := congrArg (Rat.cast (K := ℝ)) (hout xp zs)
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero] at this
    rw [← this, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro yp _
    rw [Finset.sum_mul]
  rw [hL', hR]
  refine Finset.sum_le_sum fun xp _ ↦ Finset.sum_le_sum fun zs _ ↦
    Finset.sum_le_sum fun yp _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hf : fe xp zs yp z = 0
  · simp [hf]
  · obtain ⟨h1, h2⟩ := hsup xp zs yp z hf
    exact mul_le_mul_of_nonneg_left (hle xp zs yp z h1 h2) (Rat.cast_nonneg.mpr (hnn xp zs yp z))

/-- **Master 4-way 2-step domination theorem on `Fin 32`** at `u₀ = 1241 / 2000 = 0.6205`. -/
theorem twoStep_dom
    (g_un h_un : Fin 32 → ℝ)
    (g_o1 h_o1 g_o3 h_o3 : Fin 8 → Fin 8 → ℝ)
    (g_d0 h_d0 g_d4 h_d4 : Fin 2 → Fin 16 → ℝ)
    (hle_un : ∀ x y, bitSub y x = true → g_un y ≤ h_un x)
    (hle_o1 : ∀ xp zs yp z, bitSub yp xp = true → bitSub z zs = true → g_o1 yp z ≤ h_o1 xp zs)
    (hle_o3 : ∀ xp zs yp z, bitSub yp xp = true → bitSub z zs = true → g_o3 yp z ≤ h_o3 xp zs)
    (hle_d0 : ∀ xp zs yp z, bitSub yp xp = true → bitSub z zs = true → g_d0 yp z ≤ h_d0 xp zs)
    (hle_d4 : ∀ xp zs yp z, bitSub yp xp = true → bitSub z zs = true → g_d4 yp z ≤ h_d4 xp zs)
    (hcol_o1 : ∀ yp, g_o1 yp 0 ≤ g_un (unprojO_base yp))
    (hcol_o3 : ∀ yp, g_o3 yp 0 ≤ g_un (unprojO_base yp))
    (hcol_d0 : ∀ yp, g_d0 yp 0 ≤ g_un (unprojD_base yp))
    (hcol_d4 : ∀ yp, g_d4 yp 0 ≤ g_un (unprojD_base yp))
    (hexp_o1 : ∀ x, (x.1 >>> 1) &&& 1 = 1 → ∑ zs : Fin 8, (reachPo1 zs : ℝ) * h_o1 (projO x) zs ≤ h_un x)
    (hexp_o3 : ∀ x, (x.1 >>> 3) &&& 1 = 1 → ∑ zs : Fin 8, (reachPo1 zs : ℝ) * h_o3 (projO x) zs ≤ h_un x)
    (hexp_d0 : ∀ x, x.1 &&& 1 = 1 → ∑ zs : Fin 16, (reachPd0 zs : ℝ) * h_d0 (projD x) zs ≤ h_un x)
    (hexp_d4 : ∀ x, (x.1 >>> 4) &&& 1 = 1 → ∑ zs : Fin 16, (reachPd0 zs : ℝ) * h_d4 (projD x) zs ≤ h_un x) :
    (∑ y : Fin 32, if isUnexp y then (targetQ 5 y : ℝ) * g_un y else 0) +
    (∑ yp : Fin 8, ∑ z : Fin 8, (targetQ 5 (unprojO1 yp) : ℝ) * (targetQ 3 z : ℝ) * g_o1 yp z) +
    (∑ yp : Fin 8, ∑ z : Fin 8, (targetQ 5 (unprojO3 yp) : ℝ) * (targetQ 3 z : ℝ) * g_o3 yp z) +
    (∑ yp : Fin 2, ∑ z : Fin 16, (targetQ 5 (unprojD0 yp) : ℝ) * (targetQ 4 z : ℝ) * g_d0 yp z) +
    (∑ yp : Fin 2, ∑ z : Fin 16, (targetQ 5 (unprojD4 yp) : ℝ) * (targetQ 4 z : ℝ) * g_d4 yp z) ≤
    ∑ x : Fin 32, (reachP5 x : ℝ) * h_un x := by
  have hfu :
      (∑ y : Fin 32, if isUnexp y then (targetQ 5 y : ℝ) * g_un y else 0) +
      (∑ yp : Fin 8, (qcol_o1 yp : ℝ) * g_un (unprojO_base yp)) +
      (∑ yp : Fin 8, (qcol_o3 yp : ℝ) * g_un (unprojO_base yp)) +
      (∑ yp : Fin 2, (qcol_d0 yp : ℝ) * g_un (unprojD_base yp)) +
      (∑ yp : Fin 2, (qcol_d4 yp : ℝ) * g_un (unprojD_base yp)) ≤
      ∑ x : Fin 32, (pu x : ℝ) * h_un x := by
    have hL :
        (∑ y : Fin 32, if isUnexp y then (targetQ 5 y : ℝ) * g_un y else 0) +
        (∑ yp : Fin 8, (qcol_o1 yp : ℝ) * g_un (unprojO_base yp)) +
        (∑ yp : Fin 8, (qcol_o3 yp : ℝ) * g_un (unprojO_base yp)) +
        (∑ yp : Fin 2, (qcol_d0 yp : ℝ) * g_un (unprojD_base yp)) +
        (∑ yp : Fin 2, (qcol_d4 yp : ℝ) * g_un (unprojD_base yp)) =
        ∑ x : Fin 32, ∑ y : Fin 32, (fu x y : ℝ) * g_un y := by
      have hO : (∑ yp : Fin 8, (qcol_o1 yp : ℝ) * g_un (unprojO_base yp)) +
          (∑ yp : Fin 8, (qcol_o3 yp : ℝ) * g_un (unprojO_base yp)) =
          ∑ y : Fin 32, (∑ yp : Fin 8, if unprojO_base yp = y then (qcol_o1 yp : ℝ) + (qcol_o3 yp : ℝ) else 0) * g_un y := by
        rw [← Finset.sum_add_distrib]
        calc ∑ yp : Fin 8, ((qcol_o1 yp : ℝ) * g_un (unprojO_base yp) + (qcol_o3 yp : ℝ) * g_un (unprojO_base yp))
            = ∑ yp : Fin 8, ∑ y : Fin 32,
                if unprojO_base yp = y then ((qcol_o1 yp : ℝ) + (qcol_o3 yp : ℝ)) * g_un y else 0 := by
              apply Finset.sum_congr rfl; intro yp _; simp [add_mul]
          _ = ∑ y : Fin 32, ∑ yp : Fin 8,
                if unprojO_base yp = y then ((qcol_o1 yp : ℝ) + (qcol_o3 yp : ℝ)) * g_un y else 0 := by
              rw [Finset.sum_comm]
          _ = _ := by
              apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro yp _; split_ifs <;> ring
      have hD : (∑ yp : Fin 2, (qcol_d0 yp : ℝ) * g_un (unprojD_base yp)) +
          (∑ yp : Fin 2, (qcol_d4 yp : ℝ) * g_un (unprojD_base yp)) =
          ∑ y : Fin 32, (∑ yp : Fin 2, if unprojD_base yp = y then (qcol_d0 yp : ℝ) + (qcol_d4 yp : ℝ) else 0) * g_un y := by
        rw [← Finset.sum_add_distrib]
        calc ∑ yp : Fin 2, ((qcol_d0 yp : ℝ) * g_un (unprojD_base yp) + (qcol_d4 yp : ℝ) * g_un (unprojD_base yp))
            = ∑ yp : Fin 2, ∑ y : Fin 32,
                if unprojD_base yp = y then ((qcol_d0 yp : ℝ) + (qcol_d4 yp : ℝ)) * g_un y else 0 := by
              apply Finset.sum_congr rfl; intro yp _; simp [add_mul]
          _ = ∑ y : Fin 32, ∑ yp : Fin 2,
                if unprojD_base yp = y then ((qcol_d0 yp : ℝ) + (qcol_d4 yp : ℝ)) * g_un y else 0 := by
              rw [Finset.sum_comm]
          _ = _ := by
              apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro yp _; split_ifs <;> ring
      have hU : (∑ y : Fin 32, if isUnexp y then (targetQ 5 y : ℝ) * g_un y else 0) =
          ∑ y : Fin 32, (if isUnexp y then (targetQ 5 y : ℝ) else 0) * g_un y := by
        apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
      calc (∑ y : Fin 32, if isUnexp y then (targetQ 5 y : ℝ) * g_un y else 0) +
            (∑ yp : Fin 8, (qcol_o1 yp : ℝ) * g_un (unprojO_base yp)) +
            (∑ yp : Fin 8, (qcol_o3 yp : ℝ) * g_un (unprojO_base yp)) +
            (∑ yp : Fin 2, (qcol_d0 yp : ℝ) * g_un (unprojD_base yp)) +
            (∑ yp : Fin 2, (qcol_d4 yp : ℝ) * g_un (unprojD_base yp))
          = (∑ y : Fin 32, (if isUnexp y then (targetQ 5 y : ℝ) else 0) * g_un y) +
            ((∑ yp : Fin 8, (qcol_o1 yp : ℝ) * g_un (unprojO_base yp)) +
              (∑ yp : Fin 8, (qcol_o3 yp : ℝ) * g_un (unprojO_base yp))) +
            ((∑ yp : Fin 2, (qcol_d0 yp : ℝ) * g_un (unprojD_base yp)) +
              (∑ yp : Fin 2, (qcol_d4 yp : ℝ) * g_un (unprojD_base yp))) := by rw [hU]; ring
        _ = ∑ y : Fin 32,
              ((if isUnexp y then (targetQ 5 y : ℝ) else 0) +
               (∑ yp : Fin 8, if unprojO_base yp = y then (qcol_o1 yp : ℝ) + (qcol_o3 yp : ℝ) else 0) +
               (∑ yp : Fin 2, if unprojD_base yp = y then (qcol_d0 yp : ℝ) + (qcol_d4 yp : ℝ) else 0)) * g_un y := by
            rw [hO, hD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro y _; ring
        _ = ∑ y : Fin 32, (∑ x : Fin 32, (fu x y : ℝ)) * g_un y := by
            apply Finset.sum_congr rfl; intro y _
            have := congrArg (Rat.cast (K := ℝ)) (fu_valid.2.2.2 y)
            simp only [Rat.cast_sum, Rat.cast_add, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero] at this
            rw [← this]
        _ = ∑ x : Fin 32, ∑ y : Fin 32, (fu x y : ℝ) * g_un y := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
    have hR : ∑ x : Fin 32, (pu x : ℝ) * h_un x =
        ∑ x : Fin 32, ∑ y : Fin 32, (fu x y : ℝ) * h_un x := by
      apply Finset.sum_congr rfl; intro x _
      rw [← fu_valid.2.2.1 x, Rat.cast_sum, Finset.sum_mul]
    rw [hL, hR]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hf : fu x y = 0
    · simp [hf]
    · exact mul_le_mul_of_nonneg_left (hle_un x y (fu_valid.2.1 x y hf)) (Rat.cast_nonneg.mpr (fu_valid.1 x y))
  have hbo1 := bucket_dom fe_o1 reachPo1 pe_o1 projO unprojO1 qkeep_o1 (targetQ 3)
    fe_o1_valid.1 fe_o1_valid.2.1 fe_o1_valid.2.2.1 fe_o1_valid.2.2.2 g_o1 h_o1 hle_o1
  have hbo3 := bucket_dom fe_o3 reachPo1 pe_o3 projO unprojO3 qkeep_o3 (targetQ 3)
    fe_o3_valid.1 fe_o3_valid.2.1 fe_o3_valid.2.2.1 fe_o3_valid.2.2.2 g_o3 h_o3 hle_o3
  have hbd0 := bucket_dom fe_d0 reachPd0 pe_d0 projD unprojD0 qkeep_d0 (targetQ 4)
    fe_d0_valid.1 fe_d0_valid.2.1 fe_d0_valid.2.2.1 fe_d0_valid.2.2.2 g_d0 h_d0 hle_d0
  have hbd4 := bucket_dom fe_d4 reachPd0 pe_d4 projD unprojD4 qkeep_d4 (targetQ 4)
    fe_d4_valid.1 fe_d4_valid.2.1 fe_d4_valid.2.2.1 fe_d4_valid.2.2.2 g_d4 h_d4 hle_d4
  have hsp_o1 :
      (∑ yp : Fin 8, ∑ z : Fin 8, (targetQ 5 (unprojO1 yp) : ℝ) * (targetQ 3 z : ℝ) * g_o1 yp z) ≤
      (∑ yp : Fin 8, (qcol_o1 yp : ℝ) * g_un (unprojO_base yp)) +
      (∑ yp : Fin 8, ∑ z : Fin 8,
        (if z.1 = 0 then (qkeep_o1 yp : ℝ) else (targetQ 5 (unprojO1 yp) : ℝ) * (targetQ 3 z : ℝ)) * g_o1 yp z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun yp _ ↦ ?_
    have hq := congrArg (Rat.cast (K := ℝ)) (qsplit_valid.1 yp).2.2
    push_cast at hq
    have hnn_qc : (0 : ℝ) ≤ (qcol_o1 yp : ℝ) := Rat.cast_nonneg.mpr (qsplit_valid.1 yp).1
    have h0 := mul_le_mul_of_nonneg_left (hcol_o1 yp) hnn_qc
    have hsplit : ∀ f : Fin 8 → ℝ, ∑ z : Fin 8, f z = f 0 + ∑ z ∈ Finset.univ.erase (0 : Fin 8), f z := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
    rw [hsplit, hsplit]
    have heq_rest :
        (∑ z ∈ Finset.univ.erase (0 : Fin 8), (targetQ 5 (unprojO1 yp) : ℝ) * (targetQ 3 z : ℝ) * g_o1 yp z) =
        ∑ z ∈ Finset.univ.erase (0 : Fin 8),
          (if z.1 = 0 then (qkeep_o1 yp : ℝ) else (targetQ 5 (unprojO1 yp) : ℝ) * (targetQ 3 z : ℝ)) * g_o1 yp z := by
      apply Finset.sum_congr rfl; intro z hz
      have hz0 : z.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hz) (Fin.ext h)
      simp [hz0]
    rw [heq_rest]
    simp only [Fin.val_zero, ↓reduceIte]
    linarith [show (targetQ 5 (unprojO1 yp) : ℝ) * (targetQ 3 0 : ℝ) * g_o1 yp 0 =
        ((qcol_o1 yp : ℝ) + (qkeep_o1 yp : ℝ)) * g_o1 yp 0 by rw [hq]]
  have hsp_o3 :
      (∑ yp : Fin 8, ∑ z : Fin 8, (targetQ 5 (unprojO3 yp) : ℝ) * (targetQ 3 z : ℝ) * g_o3 yp z) ≤
      (∑ yp : Fin 8, (qcol_o3 yp : ℝ) * g_un (unprojO_base yp)) +
      (∑ yp : Fin 8, ∑ z : Fin 8,
        (if z.1 = 0 then (qkeep_o3 yp : ℝ) else (targetQ 5 (unprojO3 yp) : ℝ) * (targetQ 3 z : ℝ)) * g_o3 yp z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun yp _ ↦ ?_
    have hq := congrArg (Rat.cast (K := ℝ)) (qsplit_valid.2.1 yp).2.2
    push_cast at hq
    have hnn_qc : (0 : ℝ) ≤ (qcol_o3 yp : ℝ) := Rat.cast_nonneg.mpr (qsplit_valid.2.1 yp).1
    have h0 := mul_le_mul_of_nonneg_left (hcol_o3 yp) hnn_qc
    have hsplit : ∀ f : Fin 8 → ℝ, ∑ z : Fin 8, f z = f 0 + ∑ z ∈ Finset.univ.erase (0 : Fin 8), f z := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
    rw [hsplit, hsplit]
    have heq_rest :
        (∑ z ∈ Finset.univ.erase (0 : Fin 8), (targetQ 5 (unprojO3 yp) : ℝ) * (targetQ 3 z : ℝ) * g_o3 yp z) =
        ∑ z ∈ Finset.univ.erase (0 : Fin 8),
          (if z.1 = 0 then (qkeep_o3 yp : ℝ) else (targetQ 5 (unprojO3 yp) : ℝ) * (targetQ 3 z : ℝ)) * g_o3 yp z := by
      apply Finset.sum_congr rfl; intro z hz
      have hz0 : z.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hz) (Fin.ext h)
      simp [hz0]
    rw [heq_rest]
    simp only [Fin.val_zero, ↓reduceIte]
    linarith [show (targetQ 5 (unprojO3 yp) : ℝ) * (targetQ 3 0 : ℝ) * g_o3 yp 0 =
        ((qcol_o3 yp : ℝ) + (qkeep_o3 yp : ℝ)) * g_o3 yp 0 by rw [hq]]
  have hsp_d0 :
      (∑ yp : Fin 2, ∑ z : Fin 16, (targetQ 5 (unprojD0 yp) : ℝ) * (targetQ 4 z : ℝ) * g_d0 yp z) ≤
      (∑ yp : Fin 2, (qcol_d0 yp : ℝ) * g_un (unprojD_base yp)) +
      (∑ yp : Fin 2, ∑ z : Fin 16,
        (if z.1 = 0 then (qkeep_d0 yp : ℝ) else (targetQ 5 (unprojD0 yp) : ℝ) * (targetQ 4 z : ℝ)) * g_d0 yp z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun yp _ ↦ ?_
    have hq := congrArg (Rat.cast (K := ℝ)) (qsplit_valid.2.2.1 yp).2.2
    push_cast at hq
    have hnn_qc : (0 : ℝ) ≤ (qcol_d0 yp : ℝ) := Rat.cast_nonneg.mpr (qsplit_valid.2.2.1 yp).1
    have h0 := mul_le_mul_of_nonneg_left (hcol_d0 yp) hnn_qc
    have hsplit : ∀ f : Fin 16 → ℝ, ∑ z : Fin 16, f z = f 0 + ∑ z ∈ Finset.univ.erase (0 : Fin 16), f z := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
    rw [hsplit, hsplit]
    have heq_rest :
        (∑ z ∈ Finset.univ.erase (0 : Fin 16), (targetQ 5 (unprojD0 yp) : ℝ) * (targetQ 4 z : ℝ) * g_d0 yp z) =
        ∑ z ∈ Finset.univ.erase (0 : Fin 16),
          (if z.1 = 0 then (qkeep_d0 yp : ℝ) else (targetQ 5 (unprojD0 yp) : ℝ) * (targetQ 4 z : ℝ)) * g_d0 yp z := by
      apply Finset.sum_congr rfl; intro z hz
      have hz0 : z.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hz) (Fin.ext h)
      simp [hz0]
    rw [heq_rest]
    simp only [Fin.val_zero, ↓reduceIte]
    linarith [show (targetQ 5 (unprojD0 yp) : ℝ) * (targetQ 4 0 : ℝ) * g_d0 yp 0 =
        ((qcol_d0 yp : ℝ) + (qkeep_d0 yp : ℝ)) * g_d0 yp 0 by rw [hq]]
  have hsp_d4 :
      (∑ yp : Fin 2, ∑ z : Fin 16, (targetQ 5 (unprojD4 yp) : ℝ) * (targetQ 4 z : ℝ) * g_d4 yp z) ≤
      (∑ yp : Fin 2, (qcol_d4 yp : ℝ) * g_un (unprojD_base yp)) +
      (∑ yp : Fin 2, ∑ z : Fin 16,
        (if z.1 = 0 then (qkeep_d4 yp : ℝ) else (targetQ 5 (unprojD4 yp) : ℝ) * (targetQ 4 z : ℝ)) * g_d4 yp z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun yp _ ↦ ?_
    have hq := congrArg (Rat.cast (K := ℝ)) (qsplit_valid.2.2.2 yp).2.2
    push_cast at hq
    have hnn_qc : (0 : ℝ) ≤ (qcol_d4 yp : ℝ) := Rat.cast_nonneg.mpr (qsplit_valid.2.2.2 yp).1
    have h0 := mul_le_mul_of_nonneg_left (hcol_d4 yp) hnn_qc
    have hsplit : ∀ f : Fin 16 → ℝ, ∑ z : Fin 16, f z = f 0 + ∑ z ∈ Finset.univ.erase (0 : Fin 16), f z := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
    rw [hsplit, hsplit]
    have heq_rest :
        (∑ z ∈ Finset.univ.erase (0 : Fin 16), (targetQ 5 (unprojD4 yp) : ℝ) * (targetQ 4 z : ℝ) * g_d4 yp z) =
        ∑ z ∈ Finset.univ.erase (0 : Fin 16),
          (if z.1 = 0 then (qkeep_d4 yp : ℝ) else (targetQ 5 (unprojD4 yp) : ℝ) * (targetQ 4 z : ℝ)) * g_d4 yp z := by
      apply Finset.sum_congr rfl; intro z hz
      have hz0 : z.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hz) (Fin.ext h)
      simp [hz0]
    rw [heq_rest]
    simp only [Fin.val_zero, ↓reduceIte]
    linarith [show (targetQ 5 (unprojD4 yp) : ℝ) * (targetQ 4 0 : ℝ) * g_d4 yp 0 =
        ((qcol_d4 yp : ℝ) + (qkeep_d4 yp : ℝ)) * g_d4 yp 0 by rw [hq]]
  have hre_o1 : (∑ x : Fin 32, (pe_o1 x : ℝ) * ∑ zs : Fin 8, (reachPo1 zs : ℝ) * h_o1 (projO x) zs) ≤
      ∑ x : Fin 32, (pe_o1 x : ℝ) * h_un x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h0 : pe_o1 x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hexp_o1 x (split_valid.2.2.1 x h0))
        (Rat.cast_nonneg.mpr (split_valid.1 x).2.1)
  have hre_o3 : (∑ x : Fin 32, (pe_o3 x : ℝ) * ∑ zs : Fin 8, (reachPo1 zs : ℝ) * h_o3 (projO x) zs) ≤
      ∑ x : Fin 32, (pe_o3 x : ℝ) * h_un x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h0 : pe_o3 x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hexp_o3 x (split_valid.2.2.2.1 x h0))
        (Rat.cast_nonneg.mpr (split_valid.1 x).2.2.1)
  have hre_d0 : (∑ x : Fin 32, (pe_d0 x : ℝ) * ∑ zs : Fin 16, (reachPd0 zs : ℝ) * h_d0 (projD x) zs) ≤
      ∑ x : Fin 32, (pe_d0 x : ℝ) * h_un x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h0 : pe_d0 x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hexp_d0 x (split_valid.2.2.2.2.1 x h0))
        (Rat.cast_nonneg.mpr (split_valid.1 x).2.2.2.1)
  have hre_d4 : (∑ x : Fin 32, (pe_d4 x : ℝ) * ∑ zs : Fin 16, (reachPd0 zs : ℝ) * h_d4 (projD x) zs) ≤
      ∑ x : Fin 32, (pe_d4 x : ℝ) * h_un x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h0 : pe_d4 x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hexp_d4 x (split_valid.2.2.2.2.2 x h0))
        (Rat.cast_nonneg.mpr (split_valid.1 x).2.2.2.2)
  have hsum_pe :
      (∑ x : Fin 32, (pu x : ℝ) * h_un x) +
      (∑ x : Fin 32, (pe_o1 x : ℝ) * h_un x) +
      (∑ x : Fin 32, (pe_o3 x : ℝ) * h_un x) +
      (∑ x : Fin 32, (pe_d0 x : ℝ) * h_un x) +
      (∑ x : Fin 32, (pe_d4 x : ℝ) * h_un x) =
      ∑ x : Fin 32, (reachP5 x : ℝ) * h_un x := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    have hs := congrArg (Rat.cast (K := ℝ)) (split_valid.2.1 x)
    push_cast at hs
    rw [← hs]; ring
  linarith

end SquareSite.Upper.TwoStepBridge
