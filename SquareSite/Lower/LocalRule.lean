module

public import SquareSite.Lower.LocalRuleModel
public import SquareSite.Lower.Retention
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Lemmas

public section

namespace SquareSite.Comparison.Local

/-- The record likelihoods `maskMass` used by all local tests are exactly the probabilities
produced by the hidden rule, for both orientations, at the tuned parameters. -/
theorem tuned_hidden_rule :
    ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent), ∀ o ∈ ({true, false} : Finset Bool),
      ∀ y ∈ s.masks, hiddenMass (5592361/10000000) (54253476/100000000) tunedSettings s a o y =
        maskMass (5592361/10000000) (54253476/100000000) s y a tunedSettings := by
  decide +kernel

/-- The same identity for the revised rule at `q = 279613/500000`, `h = 45/83`. -/
theorem revised_hidden_rule :
    ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent), ∀ o ∈ ({true, false} : Finset Bool),
      ∀ y ∈ s.masks, hiddenMass (279613/500000) (45/83) {} s a o y =
        maskMass (279613/500000) (45/83) s y a {} := by
  decide +kernel

end SquareSite.Comparison.Local

namespace SquareSite.Comparison.Local

/-! Algebraic induction steps of pages 4–5: the finite ratio tests imply the bounds
`R ≥ T`, `input ≥ N` and `input ≥ Z` for every real configuration of the descendant ratios
and inputs in the stated ranges. -/

theorem descendant_step {T p q LC LW LS P0 P t hin : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (htest : T*q*LS ≤ (1-T)*(p*LC + q*LW*P0)) (hP : P0 ≤ P) (hqLW : 0 ≤ q*LW)
    (hqLS : 0 ≤ q*LS) (ht : 0 ≤ t) (ht1 : t ≤ 1) (_hh : 0 ≤ hin) (hh1 : hin ≤ 1) :
    T*((p*LC + q*LW*P) + q*hin*LS*t) ≤ p*LC + q*LW*P := by
  have h1 : q*LW*P0 ≤ q*LW*P := mul_le_mul_of_nonneg_left hP hqLW
  have h2 : (1-T)*(p*LC + q*LW*P0) ≤ (1-T)*(p*LC + q*LW*P) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : hin*t ≤ 1 := by nlinarith
  have h4 : q*hin*LS*t ≤ q*LS := by nlinarith
  have h5 : T*(q*hin*LS*t) ≤ T*(q*LS) := mul_le_mul_of_nonneg_left h4 hT
  nlinarith

theorem orientation_step {N h p q LC LW LS P0 P v : ℝ} (hN : 0 ≤ N) (hNh : N ≤ h)
    (htest : N*q*LS ≤ (h-N)*(p*LC + q*LW*P0)) (hP : P0 ≤ P) (hqLW : 0 ≤ q*LW)
    (hqLS : 0 ≤ q*LS) (_hv : 0 ≤ v) (hv1 : v ≤ 1) :
    N*((p*LC + q*LW*P) + q*LS*v) ≤ h*(p*LC + q*LW*P) := by
  have h1 : q*LW*P0 ≤ q*LW*P := mul_le_mul_of_nonneg_left hP hqLW
  have h2 : (h-N)*(p*LC + q*LW*P0) ≤ (h-N)*(p*LC + q*LW*P) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : q*LS*v ≤ q*LS := by nlinarith
  have h5 : N*(q*LS*v) ≤ N*(q*LS) := mul_le_mul_of_nonneg_left h4 hN
  nlinarith

theorem same_orientation_step {Z p q LC LW LS V v w P : ℝ} (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (htest : Z*q*LW ≤ (1-Z)*(p*LC + q*LS*V*w)) (hVv : V ≤ v) (hqLSw : 0 ≤ q*LS*w)
    (hqLW : 0 ≤ q*LW) (_hP : 0 ≤ P) (hP1 : P ≤ 1) :
    Z*((p*LC + q*LS*v*w) + q*LW*P) ≤ p*LC + q*LS*v*w := by
  have h1 : q*LS*V*w ≤ q*LS*v*w := by nlinarith
  have h2 : (1-Z)*(p*LC + q*LS*V*w) ≤ (1-Z)*(p*LC + q*LS*v*w) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : q*LW*P ≤ q*LW := by nlinarith
  have h5 : Z*(q*LW*P) ≤ Z*(q*LW) := mul_le_mul_of_nonneg_left h4 hZ
  nlinarith

local notation "q₀" => (5592361/10000000 : ℚ)
local notation "h₀" => (54253476/100000000 : ℚ)

theorem tuned_recordFactor_nonneg : ∀ s ∈ shapes, ∀ y ∈ s.masks,
    ∀ a ∈ ({.weak, .strong, .both} : Finset Parent),
      0 ≤ recordFactor q₀ (retention h₀ s.majority (successes s y)) s.majority (successes s y)
        (minorityBit s y) a tunedSettings := by
  decide +kernel

/-- The three steps from the three rational ratio tests, for abstract record factors. -/
theorem steps_of_tests (q h Z V : ℚ) (j : ℕ) (isB : Prop) [Decidable isB] (LW LS LC : ℚ)
    (hW : 0 ≤ LW) (hS : 0 ≤ LS) (hq0 : 0 ≤ q) (hh : 1/5 ≤ h) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (t1 : (1-1/5)*((1-q)*LC + q*LW*(1/5)^j) > (1/5)*q*LS)
    (t2 : isB → (h-1/5)*((1-q)*LC + q*LW*(1/5)^j) > (1/5)*q*LS)
    (t3 : 0 < j → (1-Z)*((1-q)*LC + q*LS*V*(if isB then 1/(1+h*q) else 1)) > Z*q*LW) :
    let w : ℝ := if isB then 1 / (1 + (h : ℝ)*(q : ℝ)) else 1
    (∀ P t hin : ℝ, (1/5 : ℝ)^j ≤ P → 0 ≤ t → t ≤ 1 → 0 ≤ hin → hin ≤ 1 →
      (1/5)*(((1-(q:ℝ))*LC + q*LW*P) + q*hin*LS*t) ≤ (1-(q:ℝ))*LC + q*LW*P) ∧
    (isB → ∀ P v : ℝ, (1/5 : ℝ)^j ≤ P → 0 ≤ v → v ≤ 1 →
      (1/5)*(((1-(q:ℝ))*LC + q*LW*P) + q*LS*v) ≤ (h : ℝ)*((1-(q:ℝ))*LC + q*LW*P)) ∧
    (0 < j → ∀ v P : ℝ, (V:ℝ) ≤ v → 0 ≤ P → P ≤ 1 →
      (Z:ℝ)*(((1-(q:ℝ))*LC + q*LS*v*w) + q*LW*P) ≤ (1-(q:ℝ))*LC + q*LS*v*w) := by
  intro w
  have hW' : (0:ℝ) ≤ LW := by exact_mod_cast hW
  have hS' : (0:ℝ) ≤ LS := by exact_mod_cast hS
  have hq' : (0:ℝ) ≤ q := by exact_mod_cast hq0
  have hh' : (1/5:ℝ) ≤ h := by
    have := (Rat.cast_le (K := ℝ)).mpr hh; push_cast at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro P t hin hP ht ht1 hh0 hh1
    have c1 : (1/5 : ℝ)*q*LS ≤ (1-1/5)*((1-(q:ℝ))*LC + q*LW*(1/5)^j) := by
      have := (Rat.cast_le (K := ℝ)).mpr t1.le; push_cast at this; linarith
    exact descendant_step (by norm_num) (by norm_num) c1 hP (mul_nonneg hq' hW')
      (mul_nonneg hq' hS') ht ht1 hh0 hh1
  · intro hb P v hP hv hv1
    have c2 : (1/5 : ℝ)*q*LS ≤ ((h:ℝ)-1/5)*((1-(q:ℝ))*LC + q*LW*(1/5)^j) := by
      have := (Rat.cast_le (K := ℝ)).mpr (t2 hb).le; push_cast at this; linarith
    exact orientation_step (by norm_num) hh' c2 hP (mul_nonneg hq' hW')
      (mul_nonneg hq' hS') hv hv1
  · intro hj v P hv hP hP1
    have hwc : (((if isB then 1/(1+h*q) else 1 : ℚ)) : ℝ) = w := by
      simp only [w]; split_ifs <;> push_cast <;> rfl
    have c3 : (Z:ℝ)*q*LW ≤ (1-(Z:ℝ))*((1-(q:ℝ))*LC + q*LS*V*w) := by
      rw [← hwc]
      have := (Rat.cast_le (K := ℝ)).mpr (t3 hj).le; push_cast at this ⊢; linarith
    have hw : 0 ≤ w := by
      simp only [w]; split_ifs
      · have : (0:ℝ) ≤ h := le_trans (by norm_num) hh'
        positivity
      · norm_num
    exact same_orientation_step (by exact_mod_cast hZ) (by exact_mod_cast hZ1)
      c3 hv (mul_nonneg (mul_nonneg hq' hS') hw) (mul_nonneg hq' hW') hP hP1

/-- For the tuned rule, every record satisfies the three induction steps for all real
descendant products `P ≥ T^j`, cut-edge factors, and inputs, with `T = N = 1/5` and
`Z = 44000399/100000000`. -/
theorem tuned_induction_steps (s : Shape) (hs : s ∈ shapes) (y : Mask) (hy : y ∈ s.masks) :
    let j := successes s y
    let b := minorityBit s y
    let h := retention h₀ s.majority j
    let L := fun a ↦ recordFactor q₀ h s.majority j b a tunedSettings
    let w : ℝ := if b = some true then 1 / (1 + (h : ℝ)*((q₀ : ℚ) : ℝ)) else 1
    (∀ P t hin : ℝ, (1/5 : ℝ)^j ≤ P → 0 ≤ t → t ≤ 1 → 0 ≤ hin → hin ≤ 1 →
      (1/5)*(((1-((q₀:ℚ):ℝ))*(L .both : ℝ) + ((q₀:ℚ):ℝ)*(L .weak : ℝ)*P) +
        ((q₀:ℚ):ℝ)*hin*(L .strong : ℝ)*t) ≤
        (1-((q₀:ℚ):ℝ))*(L .both : ℝ) + ((q₀:ℚ):ℝ)*(L .weak : ℝ)*P) ∧
    (b = some true → ∀ P v : ℝ, (1/5 : ℝ)^j ≤ P → 0 ≤ v → v ≤ 1 →
      (1/5)*(((1-((q₀:ℚ):ℝ))*(L .both : ℝ) + ((q₀:ℚ):ℝ)*(L .weak : ℝ)*P) +
        ((q₀:ℚ):ℝ)*(L .strong : ℝ)*v) ≤
        (h : ℝ)*((1-((q₀:ℚ):ℝ))*(L .both : ℝ) + ((q₀:ℚ):ℝ)*(L .weak : ℝ)*P)) ∧
    (0 < j → ∀ v P : ℝ, ((inputFloor s.majority tunedSettings : ℚ) : ℝ) ≤ v → 0 ≤ P → P ≤ 1 →
      ((tunedSettings.sameFloor : ℚ) : ℝ)*(((1-((q₀:ℚ):ℝ))*(L .both : ℝ) +
        ((q₀:ℚ):ℝ)*(L .strong : ℝ)*v*w) + ((q₀:ℚ):ℝ)*(L .weak : ℝ)*P) ≤
        (1-((q₀:ℚ):ℝ))*(L .both : ℝ) + ((q₀:ℚ):ℝ)*(L .strong : ℝ)*v*w) := by
  intro j b h L w
  have hrt := ((Local.tuned_rule_passes.2.2).2 s hs).1 y hy
  have hnn := tuned_recordFactor_nonneg s hs y hy
  obtain ⟨t1, t2, t3⟩ := hrt
  have hh : (1/5 : ℚ) ≤ h := by
    simp only [h, retention]; split_ifs <;> norm_num
  exact steps_of_tests q₀ h tunedSettings.sameFloor (inputFloor s.majority tunedSettings) j
    (b = some true) (L .weak) (L .strong) (L .both) (hnn .weak (by decide))
    (hnn .strong (by decide)) (by norm_num) hh (by norm_num [tunedSettings])
    (by norm_num [tunedSettings]) t1 t2 t3

end SquareSite.Comparison.Local
