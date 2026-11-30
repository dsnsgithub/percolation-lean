module

public import SquareSite.LocalTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two binding inequalities in the attachment's one-parameter family. All parameter
bounds and all sign computations below use exact rational arithmetic. -/

public section

namespace SquareSite.Comparison.Local

private def triple : Shape := ⟨2, true⟩
private def leftMask : Mask := {0, 2}
private def rightMask : Mask := {1, 2}
private def fullMask : Mask := {0, 1, 2}
private def minorityAndMajority : Finset Mask := {leftMask, rightMask, fullMask}

private def joint (u d l₁ l₂ : ℚ) : ℚ :=
  2*u*(1-u+d*u)*l₁ + u^2*(1-2*d)*l₂

private def productRow (q h : ℚ) : ℚ :=
  let p := 1-q
  let u := 1-q^2
  q*joint p 0 (p*(1+h*q)) (p*(1+q)) + q*joint u (5/36) p p +
    p*joint u (6/59) (p*(1+h*q)) (p*(1+q)) - (1+q)*q*(1-p^2)

private def orientationCoeff (q : ℚ) : ℚ :=
  (1-11/25) * (1-q) * (q^2 + 6/59*(1-q^2)) - 11/25*q^2

private def orientationRow (q h : ℚ) : ℚ :=
  (1+h*q)*orientationCoeff q + (1-11/25)*q*(11/25)*(q^2 + 5/36*(1-q^2))

private theorem required_rows {q h : ℚ} (hq : 0 ≤ q) (hh : 0 ≤ h) (ok : allTests q h) :
    0 < productRow q h ∧ 0 < orientationRow q h := by
  have all := ok.2 triple (by decide +kernel)
  have prod := (all.2 minorityAndMajority (by decide +kernel)).2
  have ratios := all.1 leftMask (by decide +kernel)
  have j₀ : successes triple leftMask = 1 := by decide +kernel
  have j₁ : successes triple rightMask = 1 := by decide +kernel
  have j₂ : successes triple fullMask = 2 := by decide +kernel
  have b₀ : minorityBit triple leftMask = some true := by decide +kernel
  have b₁ : minorityBit triple rightMask = some true := by decide +kernel
  have b₂ : minorityBit triple fullMask = some true := by decide +kernel
  have c₀ : leftMask.card = 2 := by decide +kernel
  have c₁ : rightMask.card = 2 := by decide +kernel
  have c₂ : fullMask.card = 3 := by decide +kernel
  have U : leftMask ∉ ({rightMask, fullMask} : Finset Mask) := by decide +kernel
  have V : rightMask ∉ ({fullMask} : Finset Mask) := by decide +kernel
  constructor
  · rw [productMargin, minorityAndMajority, Finset.sum_insert U, Finset.sum_insert V,
      Finset.sum_singleton] at prod
    simp only [maskMass, j₀, j₁, j₂, b₀, b₁, b₂, c₀, c₁, c₂] at prod
    norm_num [triple, retention, recordFactor, majorityFactor, natural, discard] at prod
    unfold productRow joint
    linarith only [prod]
  · have z := ratios.2.2 (by rw [j₀]; decide)
    simp only [j₀, b₀] at z
    norm_num [triple, retention, recordFactor, majorityFactor, natural, discard, inputFloor] at z
    have den : 0 < 1 + h*q := by positivity
    field_simp [den.ne'] at z
    unfold orientationRow orientationCoeff
    linarith only [z]

private abbrev cutoff : ℚ := 55922790/100000000
private abbrev splitRetention : ℚ := 54222167/100000000

private theorem product_increases (q a b : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hab : a ≤ b) :
    productRow q a ≤ productRow q b := by
  have h1 : 0 ≤ 1-q := sub_nonneg.mpr hq'
  have h2 : 0 ≤ 1-q^2 := sub_nonneg.mpr (pow_le_one₀ hq hq')
  have factor : productRow q b - productRow q a =
      (b-a) * (2*q*(1-q)*q*((1-q)*q) +
        2*(1-q)*(1-q^2)*(q^2 + 6/59*(1-q^2))*((1-q)*q)) := by
    unfold productRow joint
    ring
  exact sub_nonneg.mp (factor ▸ by positivity)

private theorem orientation_decreases (q a b : ℚ) (hq : cutoff ≤ q) (hab : a ≤ b) :
    orientationRow q b ≤ orientationRow q a := by
  have h0 : 0 ≤ q := le_trans (by norm_num) hq
  let t := q-cutoff
  have ht : 0 ≤ t := sub_nonneg.mpr hq
  have he : q = cutoff + t := by dsimp [t]; ring
  have hc : 0 ≤ -orientationCoeff q := by
    rw [he]
    unfold orientationCoeff
    ring_nf
    positivity
  have heq : orientationRow q a - orientationRow q b = (b-a)*q*(-orientationCoeff q) := by
    unfold orientationRow
    ring
  exact sub_nonneg.mp (heq ▸ by positivity)

/-- The substitution maps the entire interval [cutoff,5/8) to nonnegative t.
Clearing the positive denominators gives polynomials with positive coefficients. -/
private theorem split_fails (q : ℚ) (hl : cutoff ≤ q) (hu : q < 5/8) :
    productRow q splitRetention ≤ 0 ∧ orientationRow q splitRetention ≤ 0 := by
  let t := (q-cutoff)/(5/8-q)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have hd : 0 < 1+t := by positivity
  have eqn : q = (cutoff + 5/8*t)/(1+t) := by
    apply (eq_div_iff hd.ne').mpr
    have hm : t * (5/8-q) = q-cutoff := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    linarith only [hm]
  rw [eqn]
  constructor
  · apply neg_nonneg.mp
    unfold productRow joint
    field_simp [hd.ne']
    ring_nf
    positivity
  · apply neg_nonneg.mp
    unfold orientationRow orientationCoeff
    field_simp [hd.ne']
    ring_nf
    positivity

/-- A passing global list of local tests at the left endpoint, and exclusion of every
rational retention probability at or above the right endpoint with the other constants fixed. -/
theorem retention_window :
    allTests (55922789/100000000) (677777/1250000) ∧
    ∀ q h : ℚ, 0 ≤ h → h ≤ 1 → allTests q h → q < 55922790/100000000 := by
  constructor
  · decide +kernel
  · intro q h hh _ ok
    by_contra! hq
    have h0 : 0 ≤ q := le_trans (by norm_num) hq
    have hu : q < 5/8 := by
      by_contra! h
      nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℚ) ≤ 5/8) h, ok.1, h]
    obtain ⟨hp, hz⟩ := required_rows h0 hh ok
    obtain ⟨hp', hz'⟩ := split_fails q hq hu
    rcases le_total h splitRetention with hl | hr
    · exact hp.not_ge ((product_increases q h _ h0 (hu.le.trans (by norm_num)) hl).trans hp')
    · exact hz.not_ge ((orientation_decreases q _ h hq hr).trans hz')

theorem tuned_rule_passes :
    let q : ℚ := 5592361/10000000
    let h : ℚ := 54253476/100000000
    admissible q h tunedSettings ∧ normalized q h tunedSettings ∧ allTests q h tunedSettings := by
  decide +kernel

end SquareSite.Comparison.Local
