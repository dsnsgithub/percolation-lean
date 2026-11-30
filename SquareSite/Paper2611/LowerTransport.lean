module

public import SquareSite.Paper2611.LowerModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit monotone couplings (the finite Strassen step of Lemma 2.4 in 2611.01212v1)
for every shape and every real posterior input in the interval of Lemma 2.3. -/

public section

namespace SquareSite.Paper2611

open SquareSite.Comparison.Local

private def checkPlan (s : Shape) (f g : Mask → ℚ) : List (Mask × Mask) → Bool
  | [] => decide (∀ x ∈ s.masks, f x = 0 ∧ g x = 0)
  | (i,j)::tail =>
    let c := min (f i) (g j)
    decide (i ∈ s.masks ∧ j ∈ s.masks ∧ i ⊆ j ∧ 0 ≤ c) &&
      checkPlan s (Function.update f i (f i-c)) (Function.update g j (g j-c)) tail

private theorem checkPlan_sound (s : Shape) (f g : Mask → ℚ) (steps : List (Mask × Mask))
    (h : checkPlan s f g steps = true) : ∃ w, MaskTransport s f g w := by
  induction steps generalizing f g with
  | nil =>
    have hz := of_decide_eq_true h
    exact ⟨fun _ _ ↦ 0, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
      fun i hi ↦ by simp [(hz i hi).1], fun j hj ↦ by simp [(hz j hj).2]⟩⟩
  | cons ij tail ih =>
    obtain ⟨i,j⟩ := ij
    let c := min (f i) (g j)
    obtain ⟨ha, htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hi, hj, hij, hpos⟩ := of_decide_eq_true ha
    obtain ⟨w, hw⟩ := ih _ _ htail
    refine ⟨fun x y ↦ w x y + if x=i ∧ y=j then c else 0, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro x y
      apply add_nonneg (hw.nonneg _ _)
      split_ifs <;> first | exact hpos | exact le_rfl
    · intro x y hn
      have hne : ¬ (x=i ∧ y=j) := by rintro ⟨rfl,rfl⟩; exact hn ⟨hi,hj,hij⟩
      simp [hw.supported _ _ hn, hne]
    · intro x hx
      rw [Finset.sum_add_distrib, hw.row_sum x hx]
      by_cases he : x=i
      · subst x; simp [hj, c]
      · simp [he]
    · intro y hy
      rw [Finset.sum_add_distrib, hw.col_sum y hy]
      by_cases he : y=j
      · subst y; simp [hi, c]
      · simp [he]

private def bits (n : ℕ) : Mask := (Finset.range 3).filter fun i ↦ n.testBit i = true

private def planCodes (s : Shape) : List (ℕ × ℕ) :=
  match s.majority, s.minority with
  | 0, true | 1, false => [(0,0), (0,1), (1,1)]
  | 1, true => [(0,0), (2,2), (0,2), (0,1), (1,1), (1,3), (3,3)]
  | 2, false => [(0,0), (0,1), (1,1), (1,3), (2,2), (2,3), (3,3)]
  | 2, true => [(2,2), (5,5), (6,6), (4,4), (1,1), (6,7), (3,3), (1,7), (0,4), (0,0),
      (3,7), (2,7), (0,3), (0,2), (7,7), (0,1), (5,7), (0,7)]
  | _, _ => []

private def checkedAt (s : Shape) (v : ℚ) : Bool :=
  checkPlan s (fun x ↦ (1+q₀*v)*independentMass q₀ s x)
    (fun y ↦ recordBase q₀ d₀ γ₀ s y + v*recordSlope q₀ d₀ γ₀ s y)
    ((planCodes s).map fun (i,j) ↦ (bits i, bits j))

private theorem endpoints : ∀ s ∈ shapes,
    checkedAt s (inputLow γ₀ M₀ N₀ s.majority) = true ∧ checkedAt s 1 = true := by
  decide +kernel

theorem product_normalized : ∀ s ∈ shapes, ∑ x ∈ s.masks, independentMass q₀ s x = 1 := by
  decide +kernel

private theorem realEndpoint (s : Shape) (v : ℚ) (hv : checkedAt s v = true) :
    ∃ w, MaskTransport s
      (fun x ↦ (1+(q₀ : ℝ)*(v : ℝ))*(independentMass q₀ s x : ℝ))
      (fun y ↦ (recordBase q₀ d₀ γ₀ s y : ℝ) + (v : ℝ)*(recordSlope q₀ d₀ γ₀ s y : ℝ)) w := by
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

/-- For every shape and every real input `v` in the interval of Lemma 2.3, the published
law dominates the Bernoulli(q) product law: an explicit monotone joint mass exists. -/
theorem batch_coupling (s : Shape) (hs : s ∈ shapes) (v : ℝ)
    (hl : (inputLow γ₀ M₀ N₀ s.majority : ℝ) ≤ v) (hu : v ≤ 1) :
    ∃ w, MaskTransport s (fun x ↦ (independentMass q₀ s x : ℝ))
      (fun y ↦ observedMass s v y) w := by
  let l : ℝ := inputLow γ₀ M₀ N₀ s.majority
  have bounds : ∀ t ∈ shapes, 0 ≤ inputLow γ₀ M₀ N₀ t.majority ∧
      inputLow γ₀ M₀ N₀ t.majority < 1 := by decide +kernel
  have lo : 0 ≤ l := by dsimp only [l]; exact_mod_cast (bounds s hs).1
  have lt : l < 1 := by dsimp only [l]; exact_mod_cast (bounds s hs).2
  let t := (v-l)/(1-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr lt).le
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr lt)).mpr (sub_le_sub_right hu l)
  have mix : (1-t)*l+t = v := by
    have hm : t*(1-l) = v-l := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    linarith only [hm]
  let dd := 1+(q₀ : ℝ)*v
  have hv0 : 0 ≤ v := lo.trans hl
  have hq0 : (0 : ℝ) ≤ (q₀ : ℝ) := by norm_num [q₀]
  have hd : 0 < dd := by dsimp [dd]; positivity
  obtain ⟨w₀, lowPlan⟩ := realEndpoint _ _ (endpoints s hs).1
  obtain ⟨w₁, h₁⟩ := realEndpoint _ _ (endpoints s hs).2
  refine ⟨fun i j ↦ ((1-t)*w₀ i j + t*w₁ i j)/dd, ⟨?_, ?_, ?_, ?_⟩⟩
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
    linear_combination (recordSlope q₀ d₀ γ₀ s j : ℝ) * mix

end SquareSite.Paper2611
