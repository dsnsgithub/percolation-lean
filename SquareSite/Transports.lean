module

public import SquareSite.TransportModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit monotone couplings for the tuned comparison. A plan specifies a short
order of admissible pairs. Each step transports the smaller remaining marginal.
The checker accepts only when both marginals are exhausted. -/

public section

namespace SquareSite.Comparison.Local

private def checkPlan (s : Shape) (f g : Mask → ℚ) : List (Mask × Mask) → Bool
  | [] => decide (∀ x ∈ s.masks, f x = 0 ∧ g x = 0)
  | (i,j)::tail =>
    let a := min (f i) (g j)
    decide (i ∈ s.masks ∧ j ∈ s.masks ∧ i ⊆ j ∧ 0 ≤ a) &&
      checkPlan s (Function.update f i (f i-a)) (Function.update g j (g j-a)) tail

private theorem checkPlan_sound (s : Shape) (f g : Mask → ℚ) (steps : List (Mask × Mask))
    (h : checkPlan s f g steps = true) : ∃ w, MaskTransport s f g w := by
  induction steps generalizing f g with
  | nil =>
    have hz := of_decide_eq_true h
    exact ⟨fun _ _ ↦ 0, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
      fun i hi ↦ by simp [(hz i hi).1], fun j hj ↦ by simp [(hz j hj).2]⟩⟩
  | cons ij tail ih =>
    obtain ⟨i,j⟩ := ij
    let a := min (f i) (g j)
    obtain ⟨ha, htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hi, hj, hij, hpos⟩ := of_decide_eq_true ha
    obtain ⟨w, hw⟩ := ih _ _ htail
    refine ⟨fun x y ↦ w x y + if x=i ∧ y=j then a else 0, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro x y
      apply add_nonneg (hw.nonneg _ _)
      split_ifs <;> first | exact hpos | exact le_rfl
    · intro x y hn
      have hne : ¬ (x=i ∧ y=j) := by rintro ⟨rfl,rfl⟩; exact hn ⟨hi,hj,hij⟩
      simp [hw.supported _ _ hn, hne]
    · intro x hx
      rw [Finset.sum_add_distrib, hw.row_sum x hx]
      by_cases he : x=i
      · subst x; simp [hj, a]
      · simp [he]
    · intro y hy
      rw [Finset.sum_add_distrib, hw.col_sum y hy]
      by_cases he : y=j
      · subst y; simp [hi, a]
      · simp [he]

/-- Bits zero and one are majority slots when present. The minority slot is last. -/
private def bits (n : ℕ) : Mask := (Finset.range 3).filter fun i ↦ n.testBit i = true

private def planCodes (s : Shape) : List (ℕ × ℕ) :=
  match s.majority, s.minority with
  | 0, true | 1, false => [(0,0), (0,1), (1,1)]
  | 1, true => [(0,0), (2,2), (0,2), (0,1), (1,1), (1,3), (3,3)]
  | 2, false => [(0,0), (0,1), (1,1), (1,3), (2,2), (2,3), (3,3)]
  | 2, true => [(0,0), (2,2), (4,4), (0,4), (0,1), (1,1), (5,5), (1,5),
      (1,3), (6,6), (2,6), (2,3), (3,3), (3,7), (7,7)]
  | _, _ => []

local notation "q₀" => (5592361/10000000 : ℚ)
local notation "h₀" => (54253476/100000000 : ℚ)

private def checkedAt (s : Shape) (v : ℚ) : Bool :=
  checkPlan s (fun x ↦ (1+q₀*v)*independentMass q₀ s x)
    (fun y ↦ recordBase q₀ h₀ s y tunedSettings + v*recordSlope q₀ h₀ s y tunedSettings)
    ((planCodes s).map fun (i,j) ↦ (bits i, bits j))

private theorem endpoints : ∀ s ∈ shapes,
    checkedAt s (inputFloor s.majority tunedSettings) = true ∧ checkedAt s 1 = true := by
  decide +kernel

theorem tuned_product_normalized : ∀ s ∈ shapes,
    ∑ x ∈ s.masks, independentMass q₀ s x = 1 := by decide +kernel

private theorem realEndpoint (s : Shape) (v : ℚ) (hv : checkedAt s v = true) :
    ∃ w, MaskTransport s
      (fun x ↦ (1+(q₀ : ℝ)*(v : ℝ))*(independentMass q₀ s x : ℝ))
      (fun y ↦ (recordBase q₀ h₀ s y tunedSettings : ℝ) + (v : ℝ)*(recordSlope q₀ h₀ s y tunedSettings : ℝ)) w := by
  obtain ⟨w, hw⟩ := checkPlan_sound _ _ _ _ hv
  refine ⟨fun i j ↦ (w i j : ℝ), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j; exact_mod_cast hw.nonneg i j
  · intro i j hn; exact_mod_cast hw.supported i j hn
  · intro i hi
    rw [← Rat.cast_sum, hw.row_sum i hi]
    push_cast
    rfl
  · intro j hj
    rw [← Rat.cast_sum, hw.col_sum j hj]
    push_cast
    rfl

/-- An actual monotone joint mass for every real posterior input in the certified
interval. Interpolating the unnormalised endpoint tables keeps both marginals affine. -/
theorem tuned_monotone_transport (s : Shape) (hs : s ∈ shapes) (v : ℝ)
    (hl : (inputFloor s.majority tunedSettings : ℝ) ≤ v) (hu : v ≤ 1) :
    ∃ w, MaskTransport s (fun x ↦ (independentMass q₀ s x : ℝ))
      (fun y ↦ observedMass q₀ h₀ s v y tunedSettings) w := by
  let l : ℝ := inputFloor s.majority tunedSettings
  have bounds : ∀ t ∈ shapes, 0 ≤ inputFloor t.majority tunedSettings ∧
      inputFloor t.majority tunedSettings < 1 := by decide +kernel
  have lo : 0 ≤ l := by dsimp only [l]; exact_mod_cast (bounds s hs).1
  have lt : l < 1 := by dsimp only [l]; exact_mod_cast (bounds s hs).2
  let t := (v-l)/(1-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr lt).le
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr lt)).mpr (sub_le_sub_right hu l)
  have mix : (1-t)*l+t = v := by
    have hm : t*(1-l) = v-l := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    linarith only [hm]
  let d := 1+(q₀ : ℝ)*v
  have hv0 : 0 ≤ v := lo.trans hl
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨w₀, lowPlan⟩ := realEndpoint _ _ (endpoints s hs).1
  obtain ⟨w₁, h₁⟩ := realEndpoint _ _ (endpoints s hs).2
  refine ⟨fun i j ↦ ((1-t)*w₀ i j + t*w₁ i j)/d, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (lowPlan.nonneg i j))
      (mul_nonneg ht (h₁.nonneg i j))) hd.le
  · intro i j no
    simp [lowPlan.supported i j no, h₁.supported i j no]
  · intro i hi
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      lowPlan.row_sum i hi, h₁.row_sum i hi]
    apply (div_eq_iff hd.ne').mpr
    change (1-t)*((1+(q₀ : ℝ)*l)*_) + t*((1+(q₀ : ℝ)*((1 : ℚ) : ℝ))*_) = _ * (1+(q₀ : ℝ)*v)
    push_cast
    linear_combination (q₀ : ℝ) * (independentMass q₀ s i : ℝ) * mix
  · intro j hj
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      lowPlan.col_sum j hj, h₁.col_sum j hj]
    unfold observedMass
    congr 1
    change (1-t)*(_ + l * _) + t*(_ + ((1 : ℚ) : ℝ)*_) = _
    push_cast
    linear_combination (recordSlope q₀ h₀ s j tunedSettings : ℝ) * mix

end SquareSite.Comparison.Local
