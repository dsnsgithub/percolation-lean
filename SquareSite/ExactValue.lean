module

public import SquareSite.ExactValueModel
public import SquareSite.Diamond
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Exact-value exploration: what can and cannot be said about closed forms for `p_c`.

* `farey_denominator_gap`: any fraction strictly between Farey neighbours `p₁/q₁ < p₂/q₂` has
  denominator at least `q₁ + q₂`.
* `no_small_rational`: no rational with denominator below 245935 lies in the numerical
  envelope `[0.592746050782, 0.592746050794]` (Jacobsen 2015, Mertens 2022 and two further
  published estimates all lie inside it).
* `no_small_quadratic`: no integer polynomial `c₀ + c₁ x + c₂ x²` with `|c₁|, |c₂| ≤ 100`
  (and arbitrary `c₀`) vanishes in the envelope; kernel-checked by `decide +kernel`.
* `critical_ne_two_sin_pi_div_18`: unconditionally, `p_c ≠ 2 sin (π/18)`.
* `envelope_implies`: the conditional consequences for `p_c` itself. -/

public section

open Set

namespace SquareSite.ExactValue

theorem farey_denominator_gap {p₁ q₁ p₂ q₂ a b : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * q₁ - p₁ * q₂ = 1) (h₁ : p₁ * b < a * q₁) (h₂ : a * q₂ < p₂ * b) :
    q₁ + q₂ ≤ b := by
  have e : b = q₁ * (p₂ * b - a * q₂) + q₂ * (a * q₁ - p₁ * b) := by
    have : b = b * (p₂ * q₁ - p₁ * q₂) := by rw [hdet, mul_one]
    linarith [this]
  have u : 1 ≤ p₂ * b - a * q₂ := by linarith
  have v : 1 ≤ a * q₁ - p₁ * b := by linarith
  nlinarith

theorem no_small_rational (a : ℤ) (b : ℕ) (hb0 : 0 < b) (hb : b < 245935) :
    ¬ ((592746050782 / 10 ^ 12 : ℝ) ≤ a / b ∧ (a / b : ℝ) ≤ 592746050794 / 10 ^ 12) := by
  rintro ⟨hl, hu⟩
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  rw [le_div_iff₀ hbR] at hl
  rw [div_le_iff₀ hbR] at hu
  have h₁ : (106865 : ℝ) * b < a * 180288 := by nlinarith
  have h₂ : (a : ℝ) * 65647 < 38912 * b := by nlinarith
  have h₁' : (106865 : ℤ) * b < a * 180288 := by exact_mod_cast h₁
  have h₂' : a * 65647 < (38912 : ℤ) * b := by exact_mod_cast h₂
  have := farey_denominator_gap (p₁ := 106865) (q₁ := 180288) (p₂ := 38912) (q₂ := 65647)
    (by norm_num) (by norm_num) (by norm_num) h₁' h₂'
  omega

theorem allNat_spec {n : ℕ} {f : ℕ → Bool} (h : allNat n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

theorem allInt_spec {H : ℕ} {f : ℤ → Bool} (h : allInt H f = true) :
    ∀ c : ℤ, |c| ≤ H → f c = true := by
  intro c hc
  have hc' := abs_le.1 hc
  have := allNat_spec h (c + H).toNat (by omega)
  have e : (((c + H).toNat : ℕ) : ℤ) - H = c := by omega
  rwa [e] at this

set_option maxRecDepth 100000 in
theorem quad_check :
    allInt 100 (fun c₂ ↦ allInt 100 (fun c₁ ↦ quadOK c₁ c₂)) = true := by
  decide +kernel

/-- A multiple of `m > 0` that is at least `a` is at least the least multiple above `a`. -/
theorem ceil_mul_le {m a k : ℤ} (hm : 0 < m) (h : a ≤ k * m) : (a + m - 1) / m * m ≤ k * m := by
  apply mul_le_mul_of_nonneg_right _ hm.le
  rw [Int.ediv_le_iff_le_mul hm]
  nlinarith

theorem no_small_quadratic (c₀ c₁ c₂ : ℤ) (h₁ : |c₁| ≤ 100) (h₂ : |c₂| ≤ 100)
    (hne : ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)) (x : ℝ)
    (hx : x ∈ Icc (592746050782 / 10 ^ 12 : ℝ) (592746050794 / 10 ^ 12)) :
    (c₀ : ℝ) + c₁ * x + c₂ * x ^ 2 ≠ 0 := by
  intro hroot
  by_cases hz : c₁ = 0 ∧ c₂ = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have : c₀ ≠ 0 := fun h ↦ hne ⟨h, rfl, rfl⟩
    simp at hroot
    exact this hroot
  have hok : quadOK c₁ c₂ = true :=
    allInt_spec (allInt_spec quad_check c₂ (by exact_mod_cast h₂)) c₁ (by exact_mod_cast h₁)
  have hz' : (c₁ == 0 && c₂ == 0) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    tauto
  simp only [quadOK, hz', Bool.false_or, noMultiple, decide_eq_true_eq] at hok
  -- real-valued bounds
  set y : ℝ := x * 10 ^ 12 with hy
  have hyl : (592746050782 : ℝ) ≤ y := by rw [hy]; have := hx.1; nlinarith
  have hyu : y ≤ (592746050794 : ℝ) := by rw [hy]; have := hx.2; nlinarith
  have hkey : (c₀ : ℝ) * (10 ^ 12) ^ 2 = -((c₁ : ℝ) * 10 ^ 12 * y + c₂ * y ^ 2) := by
    rw [hy]; linear_combination (10 ^ 12 : ℝ) ^ 2 * hroot
  -- linear term bounds
  have lin_lo : min ((c₁ : ℝ) * 10 ^ 12 * 592746050782) ((c₁ : ℝ) * 10 ^ 12 * 592746050794)
      ≤ (c₁ : ℝ) * 10 ^ 12 * y := by
    rcases le_total 0 (c₁ : ℝ) with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have lin_hi : (c₁ : ℝ) * 10 ^ 12 * y ≤
      max ((c₁ : ℝ) * 10 ^ 12 * 592746050782) ((c₁ : ℝ) * 10 ^ 12 * 592746050794) := by
    rcases le_total 0 (c₁ : ℝ) with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hy2l : (592746050782 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
  have hy2u : y ^ 2 ≤ (592746050794 : ℝ) ^ 2 := by nlinarith
  have sq_lo : min ((c₂ : ℝ) * 592746050782 ^ 2) ((c₂ : ℝ) * 592746050794 ^ 2) ≤ (c₂ : ℝ) * y ^ 2 := by
    rcases le_total 0 (c₂ : ℝ) with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have sq_hi : (c₂ : ℝ) * y ^ 2 ≤ max ((c₂ : ℝ) * 592746050782 ^ 2) ((c₂ : ℝ) * 592746050794 ^ 2) := by
    rcases le_total 0 (c₂ : ℝ) with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  -- transfer to integers
  set S1 := min (c₁ * scale * envLo) (c₁ * scale * envHi) with hS1
  set T1 := max (c₁ * scale * envLo) (c₁ * scale * envHi) with hT1
  set S2 := min (c₂ * envLo ^ 2) (c₂ * envHi ^ 2) with hS2
  set T2 := max (c₂ * envLo ^ 2) (c₂ * envHi ^ 2) with hT2
  set m := scale ^ 2 with hmdef
  have em : (m : ℝ) = (10 ^ 12) ^ 2 := by rw [hmdef, scale]; push_cast; ring
  have eS1 : (S1 : ℝ) = min ((c₁ : ℝ) * 10 ^ 12 * 592746050782) ((c₁ : ℝ) * 10 ^ 12 * 592746050794) := by
    rw [hS1, scale, envLo, envHi]; push_cast; ring_nf
  have eT1 : (T1 : ℝ) = max ((c₁ : ℝ) * 10 ^ 12 * 592746050782) ((c₁ : ℝ) * 10 ^ 12 * 592746050794) := by
    rw [hT1, scale, envLo, envHi]; push_cast; ring_nf
  have eS2 : (S2 : ℝ) = min ((c₂ : ℝ) * 592746050782 ^ 2) ((c₂ : ℝ) * 592746050794 ^ 2) := by
    rw [hS2, envLo, envHi]; push_cast; ring_nf
  have eT2 : (T2 : ℝ) = max ((c₂ : ℝ) * 592746050782 ^ 2) ((c₂ : ℝ) * 592746050794 ^ 2) := by
    rw [hT2, envLo, envHi]; push_cast; ring_nf
  rw [← eS1] at lin_lo
  rw [← eT1] at lin_hi
  rw [← eS2] at sq_lo
  rw [← eT2] at sq_hi
  rw [← em] at hkey
  have A : -(T1 + T2) ≤ c₀ * m := by
    have : ((-(T1 + T2) : ℤ) : ℝ) ≤ ((c₀ * m : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have B : c₀ * m ≤ -(S1 + S2) := by
    have : ((c₀ * m : ℤ) : ℝ) ≤ ((-(S1 + S2) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hm : (0 : ℤ) < m := by rw [hmdef, scale]; norm_num
  have C := ceil_mul_le hm A
  linarith

/-- Unconditional: `p_c` is not the triangular-lattice bond threshold `2 sin(π/18) ≈ 0.3473`,
since the formalized radius-two lower bound gives `p_c > 0.35518486`. -/
theorem critical_ne_two_sin_pi_div_18 :
    (criticalProbability : ℝ) ≠ 2 * Real.sin (Real.pi / 18) := by
  obtain ⟨a, ⟨ha, -, hle⟩, -⟩ := diamond_root_bound
  have hs : Real.sin (Real.pi / 18) ≤ Real.pi / 18 :=
    Real.sin_le (by positivity)
  have hpi := Real.pi_lt_d2
  intro h
  have := ha.1
  linarith

/-- Conditional on the numerical envelope of published estimates, `p_c` is neither a
rational of denominator below 245935 nor a root of `c₀ + c₁ x + c₂ x²` with `|c₁|,|c₂| ≤ 100`. -/
theorem envelope_implies
    (h : (criticalProbability : ℝ) ∈ Icc (592746050782 / 10 ^ 12 : ℝ) (592746050794 / 10 ^ 12)) :
    (∀ (a : ℤ) (b : ℕ), 0 < b → b < 245935 → (criticalProbability : ℝ) ≠ a / b) ∧
    (∀ c₀ c₁ c₂ : ℤ, |c₁| ≤ 100 → |c₂| ≤ 100 → ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) →
      (c₀ : ℝ) + c₁ * (criticalProbability : ℝ) + c₂ * (criticalProbability : ℝ) ^ 2 ≠ 0) := by
  refine ⟨fun a b hb0 hb he ↦ no_small_rational a b hb0 hb (he ▸ h), ?_⟩
  intro c₀ c₁ c₂ h₁ h₂ hne
  exact no_small_quadratic c₀ c₁ c₂ h₁ h₂ hne _ h

/-- Z² is not self-matching: its matching graph has strictly more adjacencies, so the
self-matching argument that gives `1/2` for the triangular lattice does not apply. -/
theorem matching_strictly_larger :
    ∃ a b : Site, Comparison.matchingAdjacent a b ∧ b ∉ neighbors a := by
  refine ⟨(0, 0), (1, 1), ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  simp [neighbors]

end SquareSite.ExactValue
