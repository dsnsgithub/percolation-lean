module

public import SquareSite.Paper2611.LowerModel
public import Mathlib.Basic.Real.Basic
import SquareSite.Paper2611.LowerChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Lemmas

/-! The analytic induction steps of Lemma 2.3 in 2611.01212v1, over the reals.
They show that the one-step maps used in the leaf-to-root and root-to-leaf inductions
preserve the stated intervals. The induction over exploration histories itself (and the
factorisation of Lemma 2.1 that feeds it) is not formalised here. -/

public section

namespace SquareSite.Paper2611

/-- Real form of `F(v,w) = (p+qv)/(p+qv+qw)`. -/
noncomputable def Fr (q v w : ℝ) : ℝ := ((1-q) + q*v) / ((1-q) + q*v + q*w)

theorem Fr_cast (q v w : ℚ) : Fr (q : ℝ) (v : ℝ) (w : ℝ) = ((F q v w : ℚ) : ℝ) := by
  unfold Fr F; push_cast; ring

/-- `F` increases in its first argument and decreases in its second. -/
theorem Fr_mono {q X x Y y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hX : 0 ≤ X) (hXx : X ≤ x)
    (hy : 0 ≤ y) (hyY : y ≤ Y) : Fr q X Y ≤ Fr q x y := by
  have hp : 0 < 1 - q := by linarith
  have hx : 0 ≤ x := hX.trans hXx
  have hY : 0 ≤ Y := hy.trans hyY
  unfold Fr
  rw [div_le_div_iff₀ (by nlinarith [mul_nonneg hq0.le hX, mul_nonneg hq0.le hY])
    (by nlinarith [mul_nonneg hq0.le hx, mul_nonneg hq0.le hy])]
  nlinarith [mul_nonneg hq0.le (mul_nonneg hp.le (sub_nonneg.2 hyY)),
    mul_nonneg hq0.le (mul_nonneg hq0.le (mul_nonneg hx (sub_nonneg.2 hyY))),
    mul_nonneg hq0.le (mul_nonneg hq0.le (mul_nonneg hy (sub_nonneg.2 hXx)))]

theorem Fr_le_one {q v w : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Fr q v w ≤ 1 := by
  have hp : 0 < 1 - q := by linarith
  unfold Fr
  rw [div_le_one (by nlinarith [mul_nonneg hq0.le hv, mul_nonneg hq0.le hw])]
  nlinarith [mul_nonneg hq0.le hw]

local notation "qR" => ((q₀ : ℚ) : ℝ)

private theorem q_pos : (0 : ℝ) < qR := by norm_num [q₀]
private theorem q_lt : qR < 1 := by norm_num [q₀]
private theorem T_pos : (0 : ℝ) < (T₀ : ℝ) := by norm_num [T₀]

/-- Leaf-to-root step of Lemma 2.3: if the two majority branch ratios of an expanded
successful child are at least `T`, its own double-success multiplier is at least 1,
and its minority ratio is in `[0,B]` with retention `h ∈ [0,1]`, then the child's
ratio `F(AV, hW)` lies in `[T, 1]`. -/
theorem branch_ratio_step {A r₁ r₂ h W : ℝ} (hA : 1 ≤ A) (h₁ : (T₀ : ℝ) ≤ r₁)
    (h₂ : (T₀ : ℝ) ≤ r₂) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hW0 : 0 ≤ W) (hWB : W ≤ (B q₀ : ℝ)) :
    (T₀ : ℝ) ≤ Fr qR (A*(r₁*r₂)) (h*W) ∧ Fr qR (A*(r₁*r₂)) (h*W) ≤ 1 := by
  have hT := T_pos
  have hV : (T₀ : ℝ)^2 ≤ A*(r₁*r₂) := by
    have : (T₀ : ℝ)^2 ≤ r₁*r₂ := by nlinarith
    nlinarith
  have hhW : h*W ≤ (B q₀ : ℝ) := by nlinarith
  have base : (T₀ : ℝ) ≤ Fr qR ((T₀ : ℝ)^2) (B q₀ : ℝ) := by
    have := scalar_certificate.2.1
    rw [show ((T₀ : ℝ)^2) = (((T₀^2 : ℚ)) : ℝ) from (Rat.cast_pow T₀ 2).symm, Fr_cast]
    exact_mod_cast this
  refine ⟨base.trans (Fr_mono q_pos q_lt (by positivity) hV (mul_nonneg hh0 hW0) hhW), ?_⟩
  exact Fr_le_one q_pos q_lt (by nlinarith) (mul_nonneg hh0 hW0)

/-- Type-changing step of the root-to-leaf induction: the outgoing message is at least `N`. -/
theorem type_change_message {AV hz : ℝ} (hAV : (T₀ : ℝ)^2 ≤ AV) (hz0 : 0 ≤ hz) (hz1 : hz ≤ 1) :
    (Z₀ : ℝ) ≤ (N₀ : ℝ) ∧ (N₀ : ℝ) ≤ Fr qR AV hz := by
  have c := scalar_certificate
  refine ⟨by exact_mod_cast c.2.2.2.1, ?_⟩
  have base : (N₀ : ℝ) ≤ Fr qR ((T₀ : ℝ)^2) 1 := by
    rw [show ((T₀ : ℝ)^2) = (((T₀^2 : ℚ)) : ℝ) from (Rat.cast_pow T₀ 2).symm,
      show (1 : ℝ) = ((1 : ℚ) : ℝ) by simp, Fr_cast]
    exact_mod_cast c.2.2.1
  exact base.trans (Fr_mono q_pos q_lt (by have := T_pos; positivity) hAV hz0 hz1)

/-- Generic monotone lower bound used for each row of the table in Lemma 2.3. -/
theorem message_lower {t z r tl zl R : ℝ} (htl : 0 ≤ tl) (hzl : 0 ≤ zl) (ht : tl ≤ t) (hz : zl ≤ z)
    (hr0 : 0 ≤ r) (hr : r ≤ R) : Fr qR (tl*zl) R ≤ Fr qR (t*z) r :=
  Fr_mono q_pos q_lt (mul_nonneg htl hzl)
    (mul_le_mul ht hz hzl (htl.trans ht)) hr0 hr

end SquareSite.Paper2611
