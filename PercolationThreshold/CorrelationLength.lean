import PercolationThreshold.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Correlation Lengths, Exponential Bounds, and Regular Variation
(Section 1: Propositions 1.1 & 1.2; Appendices 1 & 2: Propositions A1.1 & A2.1)

Formalizes:
- **Proposition 1.1**: Asymptotic equivalence `ξ ≍ ζ` between crossing-based and
  connectivity-based correlation lengths.
- **Proposition A1.1** (Appendix 1): Exponential upper and lower bounds on crossing
  probabilities `π_L(p)` in two dimensions via the Rescaling Lemma.
- **Proposition A2.1** (Appendix 2): Uniform integrability bound on Karamata's integral
  `J(t) = ∫_0^∞ z^k exp(-c z^ν S(t) / S(z t)) dz` as `t → 0⁺`.
- **Proposition 1.2** (Appendix 2): Approximate inversion `L_0(p_c^±(L)) ≤ L`,
  `L_0(p_c^±(L)) / L → 1`, and regular variation of `δ_±(L)` with exponent `-1/ν_±`.
-/

open scoped BigOperators Topology
open Filter MeasureTheory Set

namespace PercolationThreshold

/-! ### Proposition 1.1: Equivalence of `ξ(p)` and `ζ(p)` -/

/-- **Proposition 1.1**: Under the FKG-derived inequalities
`τ_L(p)^2 / (4 d^2) ≤ π_L(p) ≤ (L + 1)^{2 d} √(τ_{2L}(p))`,
the crossing-based inverse correlation length `ξ(p)⁻¹` and the connectivity-based
inverse correlation length `ζ(p)⁻¹` satisfy `ζ(p)⁻¹ ≤ ξ(p)⁻¹ ≤ 2 ζ(p)⁻¹` (so `ξ ≍ ζ`). -/
theorem proposition_1_1
    (d : ℕ) (hd : 1 ≤ d)
    (τ π : ℕ → ℝ → ℝ) (p : ℝ) (ζ_inv : ℝ) (_hζ : 0 < ζ_inv)
    (hτ_pos : ∀ L ≥ 1, 0 < τ L p)
    (hπ_pos : ∀ L ≥ 1, 0 < π L p)
    (hτ_lim : Tendsto (fun L : ℕ => Real.log (τ L p) / (L : ℝ)) atTop (𝓝 (-ζ_inv)))
    (hπ_upper : ∀ L ≥ 1, π L p ≤ ((L + 1 : ℕ) : ℝ) ^ (2 * d) * Real.sqrt (τ (2 * L) p))
    (hπ_lower : ∀ L ≥ 1, τ L p ^ 2 / (4 * (d : ℝ) ^ 2) ≤ π L p) :
    ζ_inv ≤ xiInv π p ∧ xiInv π p ≤ 2 * ζ_inv := by
  have hlogL : Tendsto (fun L : ℕ => Real.log ((L + 1 : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun L : ℕ => Real.log ((L + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      h1.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    have h3 : Tendsto (fun L : ℕ => ((L + 1 : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
      have : (fun L : ℕ => ((L + 1 : ℕ) : ℝ) / (L : ℝ)) =ᶠ[atTop]
          (fun L : ℕ => 1 + 1 / (L : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with L hL
        have hL' : (L : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hL']
      rw [tendsto_congr' this]
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hprod := h2.mul h3
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hL1]
  have hupper_lim : Tendsto (fun L : ℕ =>
      (2 * (d : ℝ)) * (Real.log ((L + 1 : ℕ) : ℝ) / (L : ℝ)) +
      Real.log (τ (2 * L) p) / ((2 * L : ℕ) : ℝ)) atTop (𝓝 (-ζ_inv)) := by
    have h2L_nat : Tendsto (fun L : ℕ => 2 * L) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have h2L : Tendsto (fun L : ℕ => Real.log (τ (2 * L) p) / ((2 * L : ℕ) : ℝ))
        atTop (𝓝 (-ζ_inv)) := hτ_lim.comp h2L_nat
    have hfirst : Tendsto (fun L : ℕ => (2 * (d : ℝ)) * (Real.log ((L + 1 : ℕ) : ℝ) / (L : ℝ)))
        atTop (𝓝 0) := by simpa using hlogL.const_mul (2 * (d : ℝ))
    simpa using hfirst.add h2L
  have hlower_lim : Tendsto (fun L : ℕ =>
      2 * (Real.log (τ L p) / (L : ℝ)) - Real.log (4 * (d : ℝ) ^ 2) / (L : ℝ))
      atTop (𝓝 (-2 * ζ_inv)) := by
    have h1 : Tendsto (fun L : ℕ => 2 * (Real.log (τ L p) / (L : ℝ))) atTop (𝓝 (2 * (-ζ_inv))) :=
      hτ_lim.const_mul 2
    have h2 : Tendsto (fun L : ℕ => Real.log (4 * (d : ℝ) ^ 2) / (L : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (Real.log (4 * (d : ℝ) ^ 2))
    simpa [mul_neg] using h1.sub h2
  have hle_upper : ∀ᶠ L : ℕ in atTop,
      Real.log (π L p) / (L : ℝ) ≤
      (2 * (d : ℝ)) * (Real.log ((L + 1 : ℕ) : ℝ) / (L : ℝ)) +
      Real.log (τ (2 * L) p) / ((2 * L : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have h2L_ge : 2 * L ≥ 1 := by omega
    have hτ2L : 0 < τ (2 * L) p := hτ_pos (2 * L) h2L_ge
    have hlog := Real.log_le_log (hπ_pos L hL) (hπ_upper L hL)
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hτ2L).ne',
        Real.log_pow, Real.log_sqrt hτ2L.le] at hlog
    push_cast at hlog ⊢
    rw [div_le_iff₀ hL_pos]
    have h2ne : (2 : ℝ) * (L : ℝ) ≠ 0 := by positivity
    field_simp [hL_pos.ne', h2ne] at hlog ⊢
    linarith
  have hge_lower : ∀ᶠ L : ℕ in atTop,
      2 * (Real.log (τ L p) / (L : ℝ)) - Real.log (4 * (d : ℝ) ^ 2) / (L : ℝ) ≤
      Real.log (π L p) / (L : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hd_pos : (0 : ℝ) < 4 * (d : ℝ) ^ 2 := by positivity
    have hτL : 0 < τ L p := hτ_pos L hL
    have hlog := Real.log_le_log (div_pos (sq_pos_of_pos hτL) hd_pos) (hπ_lower L hL)
    rw [Real.log_div (sq_pos_of_pos hτL).ne' hd_pos.ne', Real.log_pow] at hlog
    push_cast at hlog
    rw [le_div_iff₀ hL_pos]
    field_simp [hL_pos.ne'] at hlog ⊢
    linarith
  have hcobdd_upper : IsCoboundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (π L p) / (L : ℝ)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -2 * ζ_inv - 1) ?_
    have h1 := hlower_lim.eventually (eventually_gt_nhds (by linarith : -2 * ζ_inv - 1 < -2 * ζ_inv))
    filter_upwards [h1, hge_lower] with L h1 h2
    linarith
  have hbdd_upper : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (π L p) / (L : ℝ)) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := -ζ_inv + 1) ?_
    have h1 := hupper_lim.eventually (eventually_lt_nhds (by linarith : -ζ_inv < -ζ_inv + 1))
    filter_upwards [h1, hle_upper] with L h1 h2
    linarith
  have hls_le : Filter.limsup (fun L : ℕ => Real.log (π L p) / (L : ℝ)) atTop ≤ -ζ_inv := by
    rw [← hupper_lim.limsup_eq]
    exact Filter.limsup_le_limsup hle_upper hcobdd_upper hupper_lim.isBoundedUnder_le
  have hls_ge : -2 * ζ_inv ≤ Filter.limsup (fun L : ℕ => Real.log (π L p) / (L : ℝ)) atTop := by
    rw [← hlower_lim.limsup_eq]
    exact Filter.limsup_le_limsup hge_lower hlower_lim.isCoboundedUnder_le hbdd_upper
  unfold xiInv
  constructor <;> linarith

/-! ### Proposition A1.1 (Appendix 1): Exponential Bounds on Crossing Probabilities -/

/-- Rescaling induction (Eq. A1.9): if `π_rect (2*L) ≤ (π_rect L)^2` whenever `π_rect L ≤ ε`,
and `π_rect L₁ ≤ ε`, then `π_rect (2^k * L₁) ≤ (π_rect L₁)^(2^k)` for all `k`. -/
lemma rescaling_iterate
    (f : ℕ → ℝ) (ε : ℝ) (hε_nonneg : 0 ≤ ε) (hε_le_one : ε ≤ 1)
    (hf_nonneg : ∀ L, 0 ≤ f L)
    (hrescale : ∀ L, f L ≤ ε → f (2 * L) ≤ f L ^ 2)
    (L₁ : ℕ) (hL₁ : f L₁ ≤ ε) :
    ∀ k : ℕ, f (2 ^ k * L₁) ≤ f L₁ ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_le : f L₁ ^ (2 ^ k) ≤ ε := by
      have h1 : f L₁ ^ (2 ^ k) ≤ ε ^ (2 ^ k) :=
        pow_le_pow_left₀ (hf_nonneg L₁) hL₁ (2 ^ k)
      have h2 : ε ^ (2 ^ k) ≤ ε ^ 1 :=
        pow_le_pow_of_le_one hε_nonneg hε_le_one (Nat.one_le_two_pow)
      simpa using h1.trans h2
    have hle_eps : f (2 ^ k * L₁) ≤ ε := ih.trans hpow_le
    have hmul : 2 ^ (k + 1) * L₁ = 2 * (2 ^ k * L₁) := by ring
    rw [hmul]
    calc f (2 * (2 ^ k * L₁))
        ≤ f (2 ^ k * L₁) ^ 2 := hrescale _ hle_eps
      _ ≤ (f L₁ ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ (hf_nonneg _) ih 2
      _ = f L₁ ^ (2 ^ (k + 1)) := by rw [← pow_mul]; ring_nf

/-- **Proposition A1.1** (Appendix 1): Exponential upper and lower bounds on crossing
probabilities in 2D from the Rescaling Lemma and correlation-length equivalence `L_0 ≍ L_1 ≍ ξ`. -/
theorem proposition_A1_1
    (π π_rect : ℕ → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (L₀ L₁ : ℕ) (hL₀ : 1 ≤ L₀) (hL₁ : 1 ≤ L₁)
    (hπ_pos : ∀ L ≥ 1, 0 < π L)
    (hπ_le_rect : ∀ L ≥ 1, π L ≤ π_rect L)
    (hrect_anti : AntitoneOn π_rect (Set.Ici 1))
    (hrescale : ∀ L ≥ 1, π_rect L ≤ ε → π_rect (2 * L) ≤ π_rect L ^ 2)
    (hL₁_bound : π_rect L₁ ≤ ε)
    (A : ℝ) (hA : 0 < A) (hL₁_le : (L₁ : ℝ) ≤ A * (L₀ : ℝ))
    (B : ℝ) (hB : 0 < B)
    (hlower_ev : ∃ N₀ : ℕ, ∀ L ≥ N₀, Real.exp (-B * (L : ℝ) / (L₀ : ℝ)) ≤ π L) :
    ∃ k > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ (L : ℕ), 1 ≤ L → k * Real.exp (-c₁ * (L : ℝ) / (L₀ : ℝ)) ≤ π L) ∧
      (∀ (L : ℕ), L₁ ≤ L → π L ≤ Real.exp (-c₂ * (L : ℝ) / (L₀ : ℝ))) := by
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  let c₂ : ℝ := (-Real.log ε) / (2 * A)
  have hc₂ : 0 < c₂ := div_pos (by linarith) (by positivity)
  have hupper : ∀ (L : ℕ), L₁ ≤ L → π L ≤ Real.exp (-c₂ * (L : ℝ) / (L₀ : ℝ)) := by
    intro L hL
    have hL_pos : 1 ≤ L := hL₁.trans hL
    let q : ℕ := L / L₁
    have hq_pos : 1 ≤ q := Nat.div_pos hL hL₁
    let k : ℕ := Nat.log 2 q
    have hk_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hmul_le : 2 ^ k * L₁ ≤ L :=
      (Nat.mul_le_mul_right L₁ hk_le).trans (Nat.div_mul_le_self L L₁)
    have hL_lt : L < 2 ^ (k + 1) * L₁ := by
      have hdiv := Nat.div_add_mod L L₁
      have hmod := Nat.mod_lt L hL₁
      have hq1 : q + 1 ≤ 2 ^ (k + 1) := hk_lt
      have hstep : L < (q + 1) * L₁ := by
        dsimp [q]; nlinarith
      exact hstep.trans_le (Nat.mul_le_mul_right L₁ hq1)
    have hiter : π_rect (2 ^ k * L₁) ≤ π_rect L₁ ^ (2 ^ k) := by
      have hiter' := rescaling_iterate (fun m => if 1 ≤ m then π_rect m else 0) ε hε0.le hε1.le
        (fun m => by
          split_ifs with hm
          · exact (hπ_pos m hm).le.trans (hπ_le_rect m hm)
          · exact le_rfl)
        (fun m hm => by
          by_cases hm1 : 1 ≤ m
          · have h2m : 1 ≤ 2 * m := by omega
            simp only [hm1, h2m, ↓reduceIte] at hm ⊢
            exact hrescale m hm1 hm
          · have hm0 : m = 0 := by omega
            subst hm0; simp)
        L₁ (by simp only [hL₁, ↓reduceIte]; exact hL₁_bound) k
      have h2kL1 : 1 ≤ 2 ^ k * L₁ := Nat.mul_pos (by positivity) hL₁
      simpa [h2kL1, hL₁] using hiter'
    have h2kL1_ge : 1 ≤ 2 ^ k * L₁ := Nat.mul_pos (by positivity) hL₁
    have h1 : π L ≤ π_rect (2 ^ k * L₁) :=
      (hπ_le_rect L hL_pos).trans (hrect_anti h2kL1_ge hL_pos hmul_le)
    have h2 : π_rect L₁ ^ (2 ^ k) ≤ ε ^ (2 ^ k) :=
      pow_le_pow_left₀ ((hπ_pos L₁ hL₁).le.trans (hπ_le_rect L₁ hL₁)) hL₁_bound (2 ^ k)
    have h3 : ε ^ (2 ^ k) = Real.exp ((2 ^ k : ℕ) * Real.log ε) := by
      rw [Real.exp_nat_mul, Real.exp_log hε0]
    have h4 : (2 ^ k : ℕ) * Real.log ε ≤ -c₂ * (L : ℝ) / (L₀ : ℝ) := by
      have hL_ltR : (L : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) * (L₁ : ℝ) := by
        have hlt_nat : L < 2 * (2 ^ k) * L₁ := by
          simpa [pow_succ', mul_assoc] using hL_lt
        exact_mod_cast hlt_nat
      have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀
      have hL_le_A : (L : ℝ) / (2 * A * (L₀ : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (L : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) * (A * (L₀ : ℝ)) := by
          have h2k_nn : (0 : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by positivity
          exact hL_ltR.le.trans (mul_le_mul_of_nonneg_left hL₁_le h2k_nn)
        linarith
      have hneg : -c₂ * (L : ℝ) / (L₀ : ℝ) = ((L : ℝ) / (2 * A * (L₀ : ℝ))) * Real.log ε := by
        dsimp [c₂]; ring
      rw [hneg]
      exact mul_le_mul_of_nonpos_right hL_le_A hlogε.le
    calc π L ≤ π_rect (2 ^ k * L₁) := h1
      _ ≤ π_rect L₁ ^ (2 ^ k) := hiter
      _ ≤ ε ^ (2 ^ k) := h2
      _ = Real.exp ((2 ^ k : ℕ) * Real.log ε) := h3
      _ ≤ Real.exp (-c₂ * (L : ℝ) / (L₀ : ℝ)) := Real.exp_le_exp.mpr h4
  rcases hlower_ev with ⟨N₀, hN₀⟩
  let S := (Finset.Ico 1 N₀).image (fun L => π L)
  let k : ℝ := if hS : S.Nonempty then min 1 (S.min' hS) else 1
  have hk_pos : 0 < k := by
    dsimp [k]
    split_ifs with hS
    · apply lt_min one_pos
      have hmem := Finset.min'_mem S hS
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨L, hL, hEq⟩
      rw [← hEq]
      exact hπ_pos L (Finset.mem_Ico.mp hL).1
    · exact one_pos
  have hk_le_one : k ≤ 1 := by
    dsimp [k]; split_ifs; exact min_le_left _ _; exact le_rfl
  refine ⟨k, hk_pos, B, hB, c₂, hc₂, ?_, hupper⟩
  intro L hL
  by_cases hLN : N₀ ≤ L
  · calc k * Real.exp (-B * (L : ℝ) / (L₀ : ℝ))
        ≤ 1 * Real.exp (-B * (L : ℝ) / (L₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le_one (Real.exp_pos _).le
      _ = Real.exp (-B * (L : ℝ) / (L₀ : ℝ)) := one_mul _
      _ ≤ π L := hN₀ L hLN
  · have hmem : π L ∈ S := Finset.mem_image.mpr ⟨L, Finset.mem_Ico.mpr ⟨hL, by omega⟩, rfl⟩
    have hS : S.Nonempty := ⟨π L, hmem⟩
    have hk_le : k ≤ π L := by
      dsimp [k]
      simp only [hS, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.min'_le S _ hmem)
    have hexp_le : Real.exp (-B * (L : ℝ) / (L₀ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀
      have hpos : 0 ≤ B * (L : ℝ) / (L₀ : ℝ) := by positivity
      have hneg : -B * (L : ℝ) / (L₀ : ℝ) = -(B * (L : ℝ) / (L₀ : ℝ)) := by ring
      linarith
    calc k * Real.exp (-B * (L : ℝ) / (L₀ : ℝ))
        ≤ k * 1 := mul_le_mul_of_nonneg_left hexp_le hk_pos.le
      _ = k := mul_one k
      _ ≤ π L := hk_le

/-! ### Proposition A2.1 (Appendix 2): Uniform Bound on Karamata's Integral -/

/-- Auxiliary integrability: for `K > 0`, `p > 0`, `k : ℕ`, the function
`z ↦ z^k * exp(-K * z^p)` is integrable on `(1, ∞)`. -/
lemma integrableOn_pow_mul_exp_neg_rpow {K p : ℝ} (hK : 0 < K) (hp : 0 < p) (k : ℕ) :
    IntegrableOn (fun z : ℝ => z ^ k * Real.exp (-K * z ^ p)) (Set.Ioi 1) volume := by
  let m : ℕ := Nat.ceil (((k : ℝ) + 2) / p)
  have hmp : (k : ℝ) + 2 ≤ (m : ℝ) * p := by
    have := Nat.le_ceil (((k : ℝ) + 2) / p)
    exact (div_le_iff₀ hp).mp this
  let C : ℝ := (m.factorial : ℝ) / K ^ m
  have hdom : IntegrableOn (fun z : ℝ => C * z ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun z : ℝ => z ^ k * Real.exp (-K * z ^ p)) (Set.Ioi 1) := by
      refine (continuousOn_pow k).mul (Real.continuous_exp.comp_continuousOn ?_)
      refine continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const ?_)
      intro z hz
      exact Or.inl (lt_trans zero_lt_one (Set.mem_Ioi.mp hz)).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz_pos : 0 < z := lt_trans zero_lt_one hz
    have hge1 : 1 ≤ z := hz.le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz_pos.le k) (Real.exp_pos _).le)]
    have hu_nn : 0 ≤ K * z ^ p := by positivity
    have hexp_ge : (K * z ^ p) ^ m / (m.factorial : ℝ) ≤ Real.exp (K * z ^ p) :=
      Real.pow_div_factorial_le_exp (K * z ^ p) hu_nn m
    have hexp_inv : Real.exp (-K * z ^ p) ≤ (m.factorial : ℝ) / (K * z ^ p) ^ m := by
      rw [neg_mul, Real.exp_neg, ← one_div]
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      rw [one_mul]
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      linarith [(div_le_iff₀ hfac).mp hexp_ge]
    have hrpow : z ^ ((k : ℝ) + 2) ≤ (z ^ p) ^ m := by
      rw [← Real.rpow_natCast (z ^ p) m, ← Real.rpow_mul hz_pos.le, mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le hge1 hmp
    have hpow_eq : z ^ k * z ^ (2 : ℝ) = z ^ ((k : ℝ) + 2) := by
      rw [← Real.rpow_natCast z k, ← Real.rpow_add hz_pos]
    calc z ^ k * Real.exp (-K * z ^ p)
        ≤ z ^ k * ((m.factorial : ℝ) / (K * z ^ p) ^ m) :=
          mul_le_mul_of_nonneg_left hexp_inv (pow_nonneg hz_pos.le k)
      _ = C * (z ^ k / (z ^ p) ^ m) := by dsimp [C]; rw [mul_pow]; ring
      _ ≤ C * (z ^ k / z ^ ((k : ℝ) + 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
          exact div_le_div_of_nonneg_left (pow_nonneg hz_pos.le k) (Real.rpow_pos_of_pos hz_pos _) hrpow
      _ = C * z ^ (-2 : ℝ) := by
          rw [← hpow_eq, ← div_div, div_self (pow_pos hz_pos k).ne', one_div, Real.rpow_neg hz_pos.le]

/-- Pointwise Karamata bound (Appendix 2, Eqs. A2.4–A2.7):
There exist `x₀ > 0` and `K > 0` such that for all `t ∈ (0, x₀]` and `z ≥ 1`,
`K * z^(ν / 2) ≤ c * z^ν * (S t / S (z * t))`. -/
theorem karamata_pointwise_bound
    (S : ℝ → ℝ) (hS_pos : ∀ x > 0, 0 < S x)
    (hK : KaramataRep S)
    (hS_bdd : ∀ z₀ > 0, ∃ M > 0, ∀ z ≥ z₀, S z ≤ M)
    (c ν : ℝ) (hc : 0 < c) (hν : 0 < ν) :
    ∃ x₀ > 0, ∃ K > 0, ∀ t, 0 < t → t ≤ x₀ → ∀ z ≥ (1 : ℝ),
      K * z ^ (ν / 2) ≤ c * z ^ ν * (S t / S (z * t)) := by
  let μ : ℝ := ν / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hε_ev := (Metric.tendsto_nhdsWithin_nhds.mp hK.ε_tendsto) (μ / 2) (by positivity)
  rcases hε_ev with ⟨δ₁, hδ₁, hε_small⟩
  have ha_ev := (Metric.tendsto_nhdsWithin_nhds.mp hK.a_tendsto) (hK.c / 2) (by linarith [hK.c_pos])
  rcases ha_ev with ⟨δ₂, hδ₂, ha_small⟩
  let x₀ : ℝ := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hx₀_pos : 0 < x₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hx₀_le_one : x₀ ≤ 1 := min_le_left _ _
  have hε_on : ∀ u, 0 < u → u ≤ x₀ → -μ / 2 ≤ hK.ε u := by
    intro u hu0 hux
    have h1 : u ∈ Set.Ioi (0 : ℝ) := hu0
    have h2 : dist u 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      have : x₀ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have h3 := hε_small h1 h2
    rw [Real.dist_eq, sub_zero, abs_lt] at h3
    linarith
  have ha_on : ∀ u, 0 < u → u ≤ x₀ → hK.c / 2 ≤ hK.a u ∧ hK.a u ≤ 2 * hK.c := by
    intro u hu0 hux
    have h1 : u ∈ Set.Ioi (0 : ℝ) := hu0
    have h2 : dist u 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      have : x₀ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have h3 := ha_small h1 h2
    rw [Real.dist_eq, abs_lt] at h3
    constructor <;> linarith [hK.c_pos]
  obtain ⟨M, hM_pos, hM⟩ := hS_bdd x₀ hx₀_pos
  let I₀ : ℝ := ∫ u in x₀..1, hK.ε u / u
  let C_S : ℝ := (hK.c / 2) * Real.exp I₀ * x₀ ^ (-μ / 2)
  have hCS_pos : 0 < C_S := by
    dsimp [C_S]
    exact mul_pos (mul_pos (by linarith [hK.c_pos]) (Real.exp_pos _)) (Real.rpow_pos_of_pos hx₀_pos _)
  have hSt_lower : ∀ t, 0 < t → t ≤ x₀ → C_S * t ^ (μ / 2) ≤ S t := by
    intro t ht0 htx
    rw [hK.rep t ht0 (htx.trans hx₀_le_one)]
    have hsplit : ∫ u in t..1, hK.ε u / u =
        (∫ u in t..x₀, hK.ε u / u) + (∫ u in x₀..1, hK.ε u / u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hK.ε_integrable t x₀ ht0 htx hx₀_le_one)
        (hK.ε_integrable x₀ 1 hx₀_pos hx₀_le_one le_rfl)).symm
    have hint_ge : (-μ / 2) * Real.log (x₀ / t) ≤ ∫ u in t..x₀, hK.ε u / u := by
      have hlog_eq : ∫ u in t..x₀, (-μ / 2) * (1 / u) = (-μ / 2) * Real.log (x₀ / t) := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ht0 hx₀_pos]
      rw [← hlog_eq]
      apply intervalIntegral.integral_mono_on htx
      · have hc_on : ContinuousOn (fun u : ℝ => (-μ / 2) * (1 / u)) (Set.Icc t x₀) :=
          continuousOn_const.mul (continuousOn_const.div continuousOn_id
            (fun u hu => (lt_of_lt_of_le ht0 (Set.mem_Icc.mp hu).1).ne'))
        exact hc_on.intervalIntegrable_of_Icc htx
      · exact hK.ε_integrable t x₀ ht0 htx hx₀_le_one
      · intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
        have hεu := hε_on u hu0 hu.2
        have h1 : (-μ / 2) * (1 / u) = (-μ / 2) / u := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right hεu hu0.le
    have hexp_ge : x₀ ^ (-μ / 2) * t ^ (μ / 2) ≤ Real.exp (∫ u in t..x₀, hK.ε u / u) := by
      have h1 : x₀ ^ (-μ / 2) * t ^ (μ / 2) = Real.exp ((-μ / 2) * Real.log (x₀ / t)) := by
        rw [Real.log_div hx₀_pos.ne' ht0.ne',
            Real.rpow_def_of_pos hx₀_pos, Real.rpow_def_of_pos ht0, ← Real.exp_add]
        congr 1; ring
      rw [h1]
      exact Real.exp_le_exp.mpr hint_ge
    rw [hsplit, Real.exp_add]
    have ha_t := (ha_on t ht0 htx).1
    dsimp [C_S, I₀]
    have hmul1 : (hK.c / 2) * (x₀ ^ (-μ / 2) * t ^ (μ / 2) * Real.exp (∫ u in x₀..1, hK.ε u / u)) ≤
        hK.a t * (Real.exp (∫ u in t..x₀, hK.ε u / u) * Real.exp (∫ u in x₀..1, hK.ε u / u)) := by
      apply mul_le_mul ha_t _ (by positivity) (by linarith [hK.c_pos])
      exact mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
    linarith
  let K : ℝ := min (c / 4) (c * C_S * x₀ ^ (μ / 2) / M)
  have hK_pos : 0 < K := lt_min (by positivity) (by positivity)
  refine ⟨x₀, hx₀_pos, K, hK_pos, fun t ht0 htx z hz1 => ?_⟩
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  by_cases hzt : z * t ≤ x₀
  · have hzt_pos : 0 < z * t := mul_pos hz_pos ht0
    have ht_le_zt : t ≤ z * t := le_mul_of_one_le_left ht0.le hz1
    rw [hK.rep t ht0 (htx.trans hx₀_le_one), hK.rep (z * t) hzt_pos (hzt.trans hx₀_le_one)]
    have hratio_a : 1 / 4 ≤ hK.a t / hK.a (z * t) := by
      have h1 := (ha_on t ht0 htx).1
      have h2 := (ha_on (z * t) hzt_pos hzt).2
      rw [div_le_div_iff₀ (by norm_num) (hK.a_pos _ hzt_pos)]
      linarith
    have hint_diff : (∫ u in t..1, hK.ε u / u) - (∫ u in (z * t)..1, hK.ε u / u) =
        ∫ u in t..(z * t), hK.ε u / u := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hK.ε_integrable t (z * t) ht0 ht_le_zt (hzt.trans hx₀_le_one))
        (hK.ε_integrable (z * t) 1 hzt_pos (hzt.trans hx₀_le_one) le_rfl)
      linarith
    have hint_ge : (-μ / 2) * Real.log z ≤ ∫ u in t..(z * t), hK.ε u / u := by
      have hlog_eq : ∫ u in t..(z * t), (-μ / 2) * (1 / u) = (-μ / 2) * Real.log z := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ht0 hzt_pos,
            mul_div_cancel_right₀ z ht0.ne']
      rw [← hlog_eq]
      apply intervalIntegral.integral_mono_on ht_le_zt
      · have hc_on : ContinuousOn (fun u : ℝ => (-μ / 2) * (1 / u)) (Set.Icc t (z * t)) :=
          continuousOn_const.mul (continuousOn_const.div continuousOn_id
            (fun u hu => (lt_of_lt_of_le ht0 (Set.mem_Icc.mp hu).1).ne'))
        exact hc_on.intervalIntegrable_of_Icc ht_le_zt
      · exact hK.ε_integrable t (z * t) ht0 ht_le_zt (hzt.trans hx₀_le_one)
      · intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
        have hεu := hε_on u hu0 (hu.2.trans hzt)
        have h1 : (-μ / 2) * (1 / u) = (-μ / 2) / u := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right hεu hu0.le
    have hexp_ge : z ^ (-μ / 2) ≤
        Real.exp (∫ u in t..1, hK.ε u / u) / Real.exp (∫ u in (z * t)..1, hK.ε u / u) := by
      rw [← Real.exp_sub, hint_diff, Real.rpow_def_of_pos hz_pos, mul_comm (Real.log z)]
      exact Real.exp_le_exp.mpr hint_ge
    have hS_ratio : (1 / 4) * z ^ (-μ / 2) ≤
        (hK.a t * Real.exp (∫ u in t..1, hK.ε u / u)) /
        (hK.a (z * t) * Real.exp (∫ u in (z * t)..1, hK.ε u / u)) := by
      rw [mul_div_mul_comm]
      exact mul_le_mul hratio_a hexp_ge (Real.rpow_pos_of_pos hz_pos _).le
        (div_nonneg (hK.a_pos _ ht0).le (hK.a_pos _ hzt_pos).le)
    have hz_pow : z ^ (ν / 2) ≤ z ^ ν * z ^ (-μ / 2) := by
      rw [← Real.rpow_add hz_pos]
      apply Real.rpow_le_rpow_of_exponent_le hz1
      dsimp [μ]; linarith
    calc K * z ^ (ν / 2)
        ≤ (c / 4) * z ^ (ν / 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos hz_pos _).le
      _ ≤ (c / 4) * (z ^ ν * z ^ (-μ / 2)) :=
          mul_le_mul_of_nonneg_left hz_pow (by positivity)
      _ = c * z ^ ν * ((1 / 4) * z ^ (-μ / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hS_ratio (by positivity)
  · have hzt_gt : x₀ < z * t := lt_of_not_ge hzt
    have hSzt_le : S (z * t) ≤ M := hM (z * t) hzt_gt.le
    have ht_ge : x₀ / z ≤ t := (div_le_iff₀ hz_pos).mpr (by linarith)
    have hSt_ge : C_S * (x₀ / z) ^ (μ / 2) ≤ S t :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht_ge (by positivity))
        hCS_pos.le).trans (hSt_lower t ht0 htx)
    have hS_ratio : (C_S * x₀ ^ (μ / 2) / M) * z ^ (-μ / 2) ≤ S t / S (z * t) := by
      have h1 : (C_S * x₀ ^ (μ / 2) / M) * z ^ (-μ / 2) = (C_S * (x₀ / z) ^ (μ / 2)) / M := by
        have hneg_eq : -μ / 2 = -(μ / 2) := by ring
        rw [Real.div_rpow hx₀_pos.le hz_pos.le, hneg_eq, Real.rpow_neg hz_pos.le]
        ring
      rw [h1]
      exact div_le_div₀ (hS_pos t ht0).le hSt_ge (hS_pos (z * t) (mul_pos hz_pos ht0)) hSzt_le
    have hz_pow : z ^ (ν / 2) ≤ z ^ ν * z ^ (-μ / 2) := by
      rw [← Real.rpow_add hz_pos]
      apply Real.rpow_le_rpow_of_exponent_le hz1
      dsimp [μ]; linarith
    calc K * z ^ (ν / 2)
        ≤ (c * C_S * x₀ ^ (μ / 2) / M) * z ^ (ν / 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hz_pos _).le
      _ ≤ (c * C_S * x₀ ^ (μ / 2) / M) * (z ^ ν * z ^ (-μ / 2)) :=
          mul_le_mul_of_nonneg_left hz_pow (by positivity)
      _ = c * z ^ ν * ((C_S * x₀ ^ (μ / 2) / M) * z ^ (-μ / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hS_ratio (by positivity)

/-- **Proposition A2.1 (Appendix 2, Eqs. A2.2–A2.3)**:
For a slowly varying function `S` with Karamata representation, bounded above on `[z₀, ∞)`
for every `z₀ > 0`, and `c > 0`, `ν > 0`, `k : ℕ`, the integral
`J(t) = ∫_{z > 0} z^k exp(-c z^ν S(t) / S(z t)) dz` is uniformly bounded for small `t > 0`. -/
theorem proposition_A2_1
    (S : ℝ → ℝ) (hS_pos : ∀ x > 0, 0 < S x)
    (hK : KaramataRep S)
    (hS_bdd : ∀ z₀ > 0, ∃ M > 0, ∀ z ≥ z₀, S z ≤ M)
    (c ν : ℝ) (hc : 0 < c) (hν : 0 < ν) (k : ℕ) :
    ∃ t₀ > 0, ∃ B > 0, ∀ t, 0 < t → t ≤ t₀ →
      ∫ z in Set.Ioi (0 : ℝ), z ^ k * Real.exp (-c * z ^ ν * (S t / S (z * t))) ≤ B := by
  let μ : ℝ := ν / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hε_ev := (Metric.tendsto_nhdsWithin_nhds.mp hK.ε_tendsto) (μ / 2) (by positivity)
  rcases hε_ev with ⟨δ₁, hδ₁, hε_small⟩
  have ha_ev := (Metric.tendsto_nhdsWithin_nhds.mp hK.a_tendsto) (hK.c / 2) (by linarith [hK.c_pos])
  rcases ha_ev with ⟨δ₂, hδ₂, ha_small⟩
  let x₀ : ℝ := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hx₀_pos : 0 < x₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hx₀_le_one : x₀ ≤ 1 := min_le_left _ _
  have hε_on : ∀ u, 0 < u → u ≤ x₀ → -μ / 2 ≤ hK.ε u := by
    intro u hu0 hux
    have h1 : u ∈ Set.Ioi (0 : ℝ) := hu0
    have h2 : dist u 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      have : x₀ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have h3 := hε_small h1 h2
    rw [Real.dist_eq, sub_zero, abs_lt] at h3
    linarith
  have ha_on : ∀ u, 0 < u → u ≤ x₀ → hK.c / 2 ≤ hK.a u ∧ hK.a u ≤ 2 * hK.c := by
    intro u hu0 hux
    have h1 : u ∈ Set.Ioi (0 : ℝ) := hu0
    have h2 : dist u 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      have : x₀ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have h3 := ha_small h1 h2
    rw [Real.dist_eq, abs_lt] at h3
    constructor <;> linarith [hK.c_pos]
  obtain ⟨M, hM_pos, hM⟩ := hS_bdd x₀ hx₀_pos
  let I₀ : ℝ := ∫ u in x₀..1, hK.ε u / u
  let C_S : ℝ := (hK.c / 2) * Real.exp I₀ * x₀ ^ (-μ / 2)
  have hCS_pos : 0 < C_S := by
    dsimp [C_S]
    exact mul_pos (mul_pos (by linarith [hK.c_pos]) (Real.exp_pos _)) (Real.rpow_pos_of_pos hx₀_pos _)
  have hSt_lower : ∀ t, 0 < t → t ≤ x₀ → C_S * t ^ (μ / 2) ≤ S t := by
    intro t ht0 htx
    rw [hK.rep t ht0 (htx.trans hx₀_le_one)]
    have hsplit : ∫ u in t..1, hK.ε u / u =
        (∫ u in t..x₀, hK.ε u / u) + (∫ u in x₀..1, hK.ε u / u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hK.ε_integrable t x₀ ht0 htx hx₀_le_one)
        (hK.ε_integrable x₀ 1 hx₀_pos hx₀_le_one le_rfl)).symm
    have hint_ge : (-μ / 2) * Real.log (x₀ / t) ≤ ∫ u in t..x₀, hK.ε u / u := by
      have hlog_eq : ∫ u in t..x₀, (-μ / 2) * (1 / u) = (-μ / 2) * Real.log (x₀ / t) := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ht0 hx₀_pos]
      rw [← hlog_eq]
      apply intervalIntegral.integral_mono_on htx
      · have hc_on : ContinuousOn (fun u : ℝ => (-μ / 2) * (1 / u)) (Set.Icc t x₀) :=
          continuousOn_const.mul (continuousOn_const.div continuousOn_id
            (fun u hu => (lt_of_lt_of_le ht0 (Set.mem_Icc.mp hu).1).ne'))
        exact hc_on.intervalIntegrable_of_Icc htx
      · exact hK.ε_integrable t x₀ ht0 htx hx₀_le_one
      · intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
        have hεu := hε_on u hu0 hu.2
        have h1 : (-μ / 2) * (1 / u) = (-μ / 2) / u := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right hεu hu0.le
    have hexp_ge : x₀ ^ (-μ / 2) * t ^ (μ / 2) ≤ Real.exp (∫ u in t..x₀, hK.ε u / u) := by
      have h1 : x₀ ^ (-μ / 2) * t ^ (μ / 2) = Real.exp ((-μ / 2) * Real.log (x₀ / t)) := by
        rw [Real.log_div hx₀_pos.ne' ht0.ne',
            Real.rpow_def_of_pos hx₀_pos, Real.rpow_def_of_pos ht0, ← Real.exp_add]
        congr 1; ring
      rw [h1]
      exact Real.exp_le_exp.mpr hint_ge
    rw [hsplit, Real.exp_add]
    have ha_t := (ha_on t ht0 htx).1
    dsimp [C_S, I₀]
    have hmul1 : (hK.c / 2) * (x₀ ^ (-μ / 2) * t ^ (μ / 2) * Real.exp (∫ u in x₀..1, hK.ε u / u)) ≤
        hK.a t * (Real.exp (∫ u in t..x₀, hK.ε u / u) * Real.exp (∫ u in x₀..1, hK.ε u / u)) := by
      apply mul_le_mul ha_t _ (by positivity) (by linarith [hK.c_pos])
      exact mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
    linarith
  let K : ℝ := min (c / 4) (c * C_S * x₀ ^ (μ / 2) / M)
  have hK_pos : 0 < K := lt_min (by positivity) (by positivity)
  have hpointwise : ∀ t, 0 < t → t ≤ x₀ → ∀ z ≥ (1 : ℝ),
      K * z ^ (ν / 2) ≤ c * z ^ ν * (S t / S (z * t)) := by
    intro t ht0 htx z hz1
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
    by_cases hzt : z * t ≤ x₀
    · have hzt_pos : 0 < z * t := mul_pos hz_pos ht0
      have ht_le_zt : t ≤ z * t := le_mul_of_one_le_left ht0.le hz1
      rw [hK.rep t ht0 (htx.trans hx₀_le_one), hK.rep (z * t) hzt_pos (hzt.trans hx₀_le_one)]
      have hratio_a : 1 / 4 ≤ hK.a t / hK.a (z * t) := by
        have h1 := (ha_on t ht0 htx).1
        have h2 := (ha_on (z * t) hzt_pos hzt).2
        rw [div_le_div_iff₀ (by norm_num) (hK.a_pos _ hzt_pos)]
        linarith
      have hint_diff : (∫ u in t..1, hK.ε u / u) - (∫ u in (z * t)..1, hK.ε u / u) =
          ∫ u in t..(z * t), hK.ε u / u := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hK.ε_integrable t (z * t) ht0 ht_le_zt (hzt.trans hx₀_le_one))
          (hK.ε_integrable (z * t) 1 hzt_pos (hzt.trans hx₀_le_one) le_rfl)
        linarith
      have hint_ge : (-μ / 2) * Real.log z ≤ ∫ u in t..(z * t), hK.ε u / u := by
        have hlog_eq : ∫ u in t..(z * t), (-μ / 2) * (1 / u) = (-μ / 2) * Real.log z := by
          rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ht0 hzt_pos,
              mul_div_cancel_right₀ z ht0.ne']
        rw [← hlog_eq]
        apply intervalIntegral.integral_mono_on ht_le_zt
        · have hc_on : ContinuousOn (fun u : ℝ => (-μ / 2) * (1 / u)) (Set.Icc t (z * t)) :=
            continuousOn_const.mul (continuousOn_const.div continuousOn_id
              (fun u hu => (lt_of_lt_of_le ht0 (Set.mem_Icc.mp hu).1).ne'))
          exact hc_on.intervalIntegrable_of_Icc ht_le_zt
        · exact hK.ε_integrable t (z * t) ht0 ht_le_zt (hzt.trans hx₀_le_one)
        · intro u hu
          have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
          have hεu := hε_on u hu0 (hu.2.trans hzt)
          have h1 : (-μ / 2) * (1 / u) = (-μ / 2) / u := by ring
          rw [h1]
          exact div_le_div_of_nonneg_right hεu hu0.le
      have hexp_ge : z ^ (-μ / 2) ≤
          Real.exp (∫ u in t..1, hK.ε u / u) / Real.exp (∫ u in (z * t)..1, hK.ε u / u) := by
        rw [← Real.exp_sub, hint_diff, Real.rpow_def_of_pos hz_pos, mul_comm (Real.log z)]
        exact Real.exp_le_exp.mpr hint_ge
      have hS_ratio : (1 / 4) * z ^ (-μ / 2) ≤
          (hK.a t * Real.exp (∫ u in t..1, hK.ε u / u)) /
          (hK.a (z * t) * Real.exp (∫ u in (z * t)..1, hK.ε u / u)) := by
        rw [mul_div_mul_comm]
        exact mul_le_mul hratio_a hexp_ge (Real.rpow_pos_of_pos hz_pos _).le
          (div_nonneg (hK.a_pos _ ht0).le (hK.a_pos _ hzt_pos).le)
      have hz_pow : z ^ (ν / 2) ≤ z ^ ν * z ^ (-μ / 2) := by
        rw [← Real.rpow_add hz_pos]
        apply Real.rpow_le_rpow_of_exponent_le hz1
        dsimp [μ]; linarith
      calc K * z ^ (ν / 2)
          ≤ (c / 4) * z ^ (ν / 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos hz_pos _).le
        _ ≤ (c / 4) * (z ^ ν * z ^ (-μ / 2)) :=
            mul_le_mul_of_nonneg_left hz_pow (by positivity)
        _ = c * z ^ ν * ((1 / 4) * z ^ (-μ / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS_ratio (by positivity)
    · have hzt_gt : x₀ < z * t := lt_of_not_ge hzt
      have hSzt_le : S (z * t) ≤ M := hM (z * t) hzt_gt.le
      have ht_ge : x₀ / z ≤ t := (div_le_iff₀ hz_pos).mpr (by linarith)
      have hSt_ge : C_S * (x₀ / z) ^ (μ / 2) ≤ S t :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht_ge (by positivity))
          hCS_pos.le).trans (hSt_lower t ht0 htx)
      have hS_ratio : (C_S * x₀ ^ (μ / 2) / M) * z ^ (-μ / 2) ≤ S t / S (z * t) := by
        have h1 : (C_S * x₀ ^ (μ / 2) / M) * z ^ (-μ / 2) = (C_S * (x₀ / z) ^ (μ / 2)) / M := by
          have hneg_eq : -μ / 2 = -(μ / 2) := by ring
          rw [Real.div_rpow hx₀_pos.le hz_pos.le, hneg_eq, Real.rpow_neg hz_pos.le]
          ring
        rw [h1]
        exact div_le_div₀ (hS_pos t ht0).le hSt_ge (hS_pos (z * t) (mul_pos hz_pos ht0)) hSzt_le
      have hz_pow : z ^ (ν / 2) ≤ z ^ ν * z ^ (-μ / 2) := by
        rw [← Real.rpow_add hz_pos]
        apply Real.rpow_le_rpow_of_exponent_le hz1
        dsimp [μ]; linarith
      calc K * z ^ (ν / 2)
          ≤ (c * C_S * x₀ ^ (μ / 2) / M) * z ^ (ν / 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hz_pos _).le
        _ ≤ (c * C_S * x₀ ^ (μ / 2) / M) * (z ^ ν * z ^ (-μ / 2)) :=
            mul_le_mul_of_nonneg_left hz_pow (by positivity)
        _ = c * z ^ ν * ((C_S * x₀ ^ (μ / 2) / M) * z ^ (-μ / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS_ratio (by positivity)
  have hint_tail := integrableOn_pow_mul_exp_neg_rpow hK_pos (by positivity : 0 < ν / 2) k
  let B : ℝ := 1 + ∫ z in Set.Ioi (1 : ℝ), z ^ k * Real.exp (-K * z ^ (ν / 2))
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∫ z in Set.Ioi (1 : ℝ), z ^ k * Real.exp (-K * z ^ (ν / 2)) :=
      setIntegral_nonneg measurableSet_Ioi (fun z hz =>
        mul_nonneg (pow_nonneg (lt_trans zero_lt_one hz).le k) (Real.exp_pos _).le)
    linarith
  refine ⟨x₀, hx₀_pos, B, hB_pos, fun t ht0 htx => ?_⟩
  let g : ℝ → ℝ := fun z => z ^ k * Real.exp (-c * z ^ ν * (S t / S (z * t)))
  let h : ℝ → ℝ := fun z => if z ≤ 1 then (1 : ℝ) else z ^ k * Real.exp (-K * z ^ (ν / 2))
  have hg_le_h : ∀ z ∈ Set.Ioi (0 : ℝ), g z ≤ h z := by
    intro z hz
    dsimp [g, h]
    split_ifs with hz1
    · have hz_nn : 0 ≤ z := hz.le
      have hpow : z ^ k ≤ 1 := pow_le_one₀ hz_nn hz1
      have hexp : Real.exp (-c * z ^ ν * (S t / S (z * t))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ c * z ^ ν * (S t / S (z * t)) :=
          mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hz_nn ν))
            (div_nonneg (hS_pos t ht0).le (hS_pos (z * t) (mul_pos hz ht0)).le)
        linarith
      nlinarith [Real.exp_pos (-c * z ^ ν * (S t / S (z * t)))]
    · have hz_gt : 1 < z := lt_of_not_ge hz1
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le k)
      apply Real.exp_le_exp.mpr
      have := hpointwise t ht0 htx z hz_gt.le
      linarith
  have hh_int_ioc : IntegrableOn h (Set.Ioc (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun ?_ measurableSet_Ioc
    intro z hz; simp [h, hz.2]
  have hh_int_ioi : IntegrableOn h (Set.Ioi (1 : ℝ)) volume := by
    refine hint_tail.congr_fun ?_ measurableSet_Ioi
    intro z hz
    have hgt : ¬ z ≤ 1 := not_le.mpr (Set.mem_Ioi.mp hz)
    simp [h, hgt]
  have hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)) volume := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, integrableOn_union]
    exact ⟨hh_int_ioc, hh_int_ioi⟩
  have hh_val : ∫ z in Set.Ioi (0 : ℝ), h z = B := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hh_int_ioc hh_int_ioi]
    have h1 : ∫ z in Set.Ioc (0 : ℝ) 1, h z = 1 := by
      have hcongr : Set.EqOn h (fun _ => (1 : ℝ)) (Set.Ioc (0 : ℝ) 1) :=
        fun z hz => by simp [h, hz.2]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const]
      simp [Measure.real, Real.volume_Ioc]
    have h2 : ∫ z in Set.Ioi (1 : ℝ), h z =
        ∫ z in Set.Ioi (1 : ℝ), z ^ k * Real.exp (-K * z ^ (ν / 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      have hgt : ¬ z ≤ 1 := not_le.mpr (Set.mem_Ioi.mp hz)
      simp [h, hgt]
    rw [h1, h2]
  by_cases hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume
  · rw [← hh_val]
    exact setIntegral_mono_on hg_int hh_int measurableSet_Ioi hg_le_h
  · rw [integral_undef hg_int]
    exact hB_pos.le

/-! ### Proposition 1.2 (Section 1 & Appendix 2): Critical Widths and Regular Variation -/

/-- Crossing probability `π_L(p)` is continuous in `p` (it is a finite polynomial in `p`). -/
lemma continuous_crossingProb {n : ℕ} (Γ : IncreasingEvent n) :
    Continuous (fun p : ℝ => crossingProb Γ p) := by
  unfold crossingProb probBernoulli
  fun_prop

/-- **Proposition 1.2, Eq. (1.20)**: For every integer `L ≥ 1`, `L_0(p_c^-(L)) ≤ L`. -/
theorem proposition_1_2_le (M : ScalingPercolationModel) (L : ℕ) (hL : 1 ≤ L) :
    M.L0_fn (pcMinus M.L0_fn M.pc L) ≤ L := by
  have hδ := M.delta_minus_pos L hL
  let pstar : ℝ := pcMinus M.L0_fn M.pc L
  have hpstar_pos : 0 < pstar := by dsimp [pstar]; unfold deltaMinus at hδ; linarith [hδ.2]
  have hpstar_lt : pstar < M.pc := by dsimp [pstar]; unfold deltaMinus at hδ; linarith [hδ.1]
  let seq : ℕ → ℝ := fun k => pstar * (1 - 1 / ((k : ℝ) + 2))
  have hseq_lt : ∀ k, seq k < pstar := by
    intro k; dsimp [seq]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    nlinarith
  have hseq_pos : ∀ k, 0 < seq k := by
    intro k; dsimp [seq]
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 pstar) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hcomp := hinv.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    have h1 : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    simpa [seq, mul_one] using h1.const_mul pstar
  have hL0_le : ∀ k, M.L0_fn (seq k) ≤ L := by
    intro k
    by_contra hgt
    have hgt' : L < M.L0_fn (seq k) := lt_of_not_ge hgt
    have hmem : seq k ∈ {p : ℝ | 0 < p ∧ p < M.pc ∧ (L : ℝ) < (M.L0_fn p : ℝ)} :=
      ⟨hseq_pos k, (hseq_lt k).trans hpstar_lt, by exact_mod_cast hgt'⟩
    have hbdd : BddBelow {p : ℝ | 0 < p ∧ p < M.pc ∧ (L : ℝ) < (M.L0_fn p : ℝ)} :=
      ⟨0, fun p hp => hp.1.le⟩
    have hle : pstar ≤ seq k := csInf_le hbdd hmem
    linarith [hseq_lt k]
  have hL0_spec : ∀ k, 1 ≤ M.L0_fn (seq k) ∧ crossingProb (M.Γ (M.L0_fn (seq k))) (seq k) ≤ M.ε := by
    intro k
    have hlt : seq k < M.pc := (hseq_lt k).trans hpstar_lt
    have heq : M.L0_fn (seq k) = sInf {m : ℕ | 0 < m ∧ crossingProb (M.Γ m) (seq k) ≤ M.ε} := by
      rw [M.L0_eq, L0, ite_eq_left_iff]; intro h; exact absurd hlt h
    rw [heq]
    have hne : {m : ℕ | 0 < m ∧ crossingProb (M.Γ m) (seq k) ≤ M.ε}.Nonempty := by
      have hlim := M.crossing_subcritical (seq k) (hseq_pos k) hlt
      have hev := hlim.eventually (eventually_lt_nhds M.ε_pos)
      rcases (Filter.eventually_atTop.mp hev) with ⟨m₀, hm₀⟩
      exact ⟨max 1 m₀, by positivity, (hm₀ (max 1 m₀) (le_max_right _ _)).le⟩
    exact Nat.sInf_mem hne
  have hinf : ∃ m₀ ∈ Finset.Icc 1 L, ∀ N : ℕ, ∃ k ≥ N, M.L0_fn (seq k) = m₀ := by
    by_contra hall
    push Not at hall
    choose N hN using hall
    let Nmax : ℕ := (Finset.Icc 1 L).sup (fun m => if hm : m ∈ Finset.Icc 1 L then N m hm else 0)
    have hm_in : M.L0_fn (seq Nmax) ∈ Finset.Icc 1 L :=
      Finset.mem_Icc.mpr ⟨(hL0_spec Nmax).1, hL0_le Nmax⟩
    have hge : N (M.L0_fn (seq Nmax)) hm_in ≤ Nmax := by
      have hle := Finset.le_sup (f := fun m => if hm : m ∈ Finset.Icc 1 L then N m hm else 0) hm_in
      dsimp only [Nmax]
      simp only [hm_in, ↓reduceDIte] at hle
      exact hle
    exact hN (M.L0_fn (seq Nmax)) hm_in Nmax hge rfl
  rcases hinf with ⟨m₀, hm₀_mem, hm₀_inf⟩
  have hm₀_pos : 0 < m₀ := (Finset.mem_Icc.mp hm₀_mem).1
  have hm₀_le : m₀ ≤ L := (Finset.mem_Icc.mp hm₀_mem).2
  have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, M.L0_fn (seq (φ j)) = m₀ := by
    have hstep : ∀ n : ℕ, ∃ k, n < k ∧ M.L0_fn (seq k) = m₀ := by
      intro n
      obtain ⟨k, hk, heq⟩ := hm₀_inf (n + 1)
      exact ⟨k, by omega, heq⟩
    choose f hf using hstep
    let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f prev)
    refine ⟨φ, strictMono_nat_of_lt_succ (fun j => (hf (φ j)).1), ?_⟩
    intro j
    cases j with
    | zero => exact (hf 0).2
    | succ j => exact (hf (φ j)).2
  rcases hsub with ⟨φ, hφ_mono, hφ_eq⟩
  have hπ_le : crossingProb (M.Γ m₀) pstar ≤ M.ε := by
    have hlim : Tendsto (fun j => crossingProb (M.Γ m₀) (seq (φ j))) atTop
        (𝓝 (crossingProb (M.Γ m₀) pstar)) :=
      ((continuous_crossingProb (M.Γ m₀)).tendsto pstar).comp
        (hseq_tendsto.comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto hlim (Eventually.of_forall fun j => by
      rw [← hφ_eq j]; exact (hL0_spec (φ j)).2)
  have heq : M.L0_fn pstar = sInf {m : ℕ | 0 < m ∧ crossingProb (M.Γ m) pstar ≤ M.ε} := by
    rw [M.L0_eq, L0, ite_eq_left_iff]; intro h; exact absurd hpstar_lt h
  change M.L0_fn pstar ≤ L
  rw [heq]
  exact (Nat.sInf_le (s := {m : ℕ | 0 < m ∧ crossingProb (M.Γ m) pstar ≤ M.ε}) ⟨hm₀_pos, hπ_le⟩).trans hm₀_le

/-- Monotonicity of `L_0(p)` for `0 < p < p_c` (follows from Definition 1.4 and Russo's monotonicity). -/
lemma L0_mono_below (M : ScalingPercolationModel) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ < M.pc) :
    M.L0_fn p₁ ≤ M.L0_fn p₂ := by
  rw [M.L0_eq, M.L0_eq, L0, L0]
  simp only [lt_of_le_of_lt hp₁₂ hp₂, hp₂, ↓reduceIte]
  have hne₂ : {m : ℕ | 0 < m ∧ crossingProb (M.Γ m) p₂ ≤ M.ε}.Nonempty := by
    have hlim := M.crossing_subcritical p₂ (lt_of_lt_of_le hp₁ hp₁₂) hp₂
    have hev := hlim.eventually (eventually_lt_nhds M.ε_pos)
    rcases (Filter.eventually_atTop.mp hev) with ⟨m₀, hm₀⟩
    exact ⟨max 1 m₀, by positivity, (hm₀ (max 1 m₀) (le_max_right _ _)).le⟩
  have hmem₂ := Nat.sInf_mem hne₂
  apply Nat.sInf_le
  refine ⟨hmem₂.1, ?_⟩
  have hmono := M.crossing_mono (sInf {m : ℕ | 0 < m ∧ crossingProb (M.Γ m) p₂ ≤ M.ε})
    ⟨hp₁.le, (lt_of_le_of_lt hp₁₂ hp₂).le.trans M.pc_lt_one.le⟩
    ⟨(lt_of_lt_of_le hp₁ hp₁₂).le, hp₂.le.trans M.pc_lt_one.le⟩ hp₁₂
  exact hmono.trans hmem₂.2

/-- `δ_-(L) → 0` as `L → ∞`. -/
lemma deltaMinus_tendsto_zero (M : ScalingPercolationModel) :
    Tendsto (fun L : ℕ => deltaMinus M.L0_fn M.pc L) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ₁ : ℝ := min (η / 2) (M.pc / 2)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by linarith [M.pc_pos])
  have hδ₁_lt : δ₁ < M.pc := (min_le_right _ _).trans_lt (by linarith [M.pc_pos])
  let N : ℕ := max 1 (M.L0_fn (M.pc - δ₁) + 1)
  refine ⟨N, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hδ_pos := (M.delta_minus_pos L hL1).1
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
  have hle : M.pc - δ₁ ≤ pcMinus M.L0_fn M.pc L := by
    apply le_csInf
    · exact M.L0_diverges_minus L
    · intro p hp
      by_contra hlt
      have hlt' : p < M.pc - δ₁ := lt_of_not_ge hlt
      have hmono := L0_mono_below M hp.1 hlt'.le (by linarith)
      have hL_gt : M.L0_fn (M.pc - δ₁) < L := by
        have : M.L0_fn (M.pc - δ₁) + 1 ≤ L := (le_max_right _ _).trans hL
        omega
      have : (M.L0_fn p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmono.trans hL_gt.le
      linarith [hp.2.2]
  have h1 : deltaMinus M.L0_fn M.pc L ≤ δ₁ := by unfold deltaMinus; linarith
  have h2 : δ₁ ≤ η / 2 := min_le_left _ _
  linarith

/-- **Proposition 1.2, Eq. (1.21)**: `L_0(p_c^-(L)) / L → 1` as `L → ∞`. -/
theorem proposition_1_2_ratio (M : ScalingPercolationModel) :
    Tendsto (fun L : ℕ => (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hθ_lim : Tendsto (fun θ : ℝ => θ ^ M.ν_minus) (𝓝[<] 1) (𝓝 (1 ^ M.ν_minus)) :=
    ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto).mono_left nhdsWithin_le_nhds
  rw [Real.one_rpow] at hθ_lim
  have hθ_ev := hθ_lim.eventually (eventually_gt_nhds (by linarith : 1 - η / 2 < 1))
  have hθ_mem := (Filter.eventually_and.mpr ⟨hθ_ev,
    eventually_nhdsWithin_of_forall fun θ hθ => hθ⟩).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨θ, ⟨hθ_pow, hθ_lt_mem⟩, hθ_pos⟩ := hθ_mem.exists
  have hθ_lt : θ < 1 := Set.mem_Iio.mp hθ_lt_mem
  have hsv : Tendsto (fun t => M.S_minus (t * θ) / M.S_minus t) (𝓝[>] 0) (𝓝 1) :=
    M.S_minus_sv.2 θ hθ_pos
  have hδ_pos_ev : ∀ᶠ L : ℕ in atTop, 0 < deltaMinus M.L0_fn M.pc L := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (M.delta_minus_pos L hL).1
  have hδ_nhds : Tendsto (fun L : ℕ => deltaMinus M.L0_fn M.pc L) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (deltaMinus_tendsto_zero M) hδ_pos_ev
  have hsv_seq : Tendsto (fun L : ℕ =>
      M.S_minus (deltaMinus M.L0_fn M.pc L * θ) / M.S_minus (deltaMinus M.L0_fn M.pc L))
      atTop (𝓝 1) := hsv.comp hδ_nhds
  have hinv_seq : Tendsto (fun L : ℕ =>
      θ ^ M.ν_minus / (M.S_minus (deltaMinus M.L0_fn M.pc L * θ) /
        M.S_minus (deltaMinus M.L0_fn M.pc L))) atTop (𝓝 (θ ^ M.ν_minus)) := by
    have hdiv := (tendsto_const_nhds (x := θ ^ M.ν_minus)).div hsv_seq one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hev := hinv_seq.eventually (eventually_gt_nhds (by linarith : 1 - η < θ ^ M.ν_minus))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨max 1 N, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLN : N ≤ L := (le_max_right _ _).trans hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hupper : (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ) ≤ 1 := by
    rw [div_le_one hL_pos]
    exact_mod_cast proposition_1_2_le M L hL1
  have hδ := M.delta_minus_pos L hL1
  have hθ_gt : (L : ℝ) < (M.L0_fn (M.pc - θ * deltaMinus M.L0_fn M.pc L) : ℝ) := by
    have hlt_p : pcMinus M.L0_fn M.pc L < M.pc - θ * deltaMinus M.L0_fn M.pc L := by
      unfold deltaMinus at hδ ⊢; nlinarith [hδ.1, hθ_lt]
    have hne_set : {p : ℝ | 0 < p ∧ p < M.pc ∧ (L : ℝ) < (M.L0_fn p : ℝ)}.Nonempty :=
      M.L0_diverges_minus L
    obtain ⟨p, hp_mem, hp_lt⟩ := exists_lt_of_csInf_lt hne_set hlt_p
    have hmono := L0_mono_below M hp_mem.1 hp_lt.le (by nlinarith [hδ.1])
    exact hp_mem.2.2.trans_le (by exact_mod_cast hmono)
  have hpc_eq : pcMinus M.L0_fn M.pc L = M.pc - deltaMinus M.L0_fn M.pc L := by
    unfold deltaMinus; ring
  have hrep1 := M.L0_rep_minus (deltaMinus M.L0_fn M.pc L) hδ.1 hδ.2
  have hrep2 := M.L0_rep_minus (θ * deltaMinus M.L0_fn M.pc L) (mul_pos hθ_pos hδ.1)
    (by nlinarith [hδ.1, hδ.2, hθ_lt])
  have hratio_eq : (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) /
      (M.L0_fn (M.pc - θ * deltaMinus M.L0_fn M.pc L) : ℝ) =
      θ ^ M.ν_minus / (M.S_minus (deltaMinus M.L0_fn M.pc L * θ) /
        M.S_minus (deltaMinus M.L0_fn M.pc L)) := by
    rw [hpc_eq, hrep1, hrep2, Real.mul_rpow hθ_pos.le hδ.1.le, mul_comm θ (deltaMinus M.L0_fn M.pc L)]
    have hS1 : M.S_minus (deltaMinus M.L0_fn M.pc L) ≠ 0 := (M.S_minus_sv.1 _ hδ.1).ne'
    have hS2 : M.S_minus (deltaMinus M.L0_fn M.pc L * θ) ≠ 0 :=
      (M.S_minus_sv.1 _ (mul_pos hδ.1 hθ_pos)).ne'
    have hdp : deltaMinus M.L0_fn M.pc L ^ (-M.ν_minus) ≠ 0 :=
      (Real.rpow_pos_of_pos hδ.1 _).ne'
    rw [Real.rpow_neg hθ_pos.le]
    have htp : θ ^ M.ν_minus ≠ 0 := (Real.rpow_pos_of_pos hθ_pos _).ne'
    field_simp [hS1, hS2, hdp, htp]
  have hlower : 1 - η < (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ) := by
    have h1 := hN L hLN
    rw [← hratio_eq] at h1
    refine h1.trans_le ?_
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL_pos hθ_gt.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Monotonicity of `pcMinus` in `L`. -/
lemma pcMinus_mono (M : ScalingPercolationModel) {a b : ℝ} (hab : a ≤ b) :
    pcMinus M.L0_fn M.pc a ≤ pcMinus M.L0_fn M.pc b := by
  unfold pcMinus
  have hbdd : BddBelow {p : ℝ | 0 < p ∧ p < M.pc ∧ a < (M.L0_fn p : ℝ)} :=
    ⟨0, fun p hp => hp.1.le⟩
  have hne : {p : ℝ | 0 < p ∧ p < M.pc ∧ b < (M.L0_fn p : ℝ)}.Nonempty :=
    M.L0_diverges_minus b
  apply csInf_le_csInf hbdd hne
  intro p hp
  exact ⟨hp.1, hp.2.1, hab.trans_lt hp.2.2⟩

/-- **Proposition 1.2, Eq. (1.22)**: Regular variation of `δ_-(L)` at `+∞` with exponent `-1/ν_-`. -/
theorem proposition_1_2_regvar (M : ScalingPercolationModel) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun L : ℕ => deltaMinus M.L0_fn M.pc (t * (L : ℝ)) / deltaMinus M.L0_fn M.pc L)
      atTop (𝓝 (t ^ (-1 / M.ν_minus))) := by
  have hL0_real_ratio : Tendsto (fun x : ℝ => (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) / x)
      atTop (𝓝 1) := by
    have hnat := proposition_1_2_ratio M
    rw [Metric.tendsto_atTop] at hnat ⊢
    intro η hη
    let η' : ℝ := min η (1 / 2)
    have hη' : 0 < η' := lt_min hη (by norm_num)
    have hη'_le : η' ≤ η := min_le_left _ _
    have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
    obtain ⟨N, hN⟩ := hnat (η' / 3) (by positivity)
    refine ⟨max ((N : ℝ) + 2) (6 / η' + 2), fun x hx => ?_⟩
    have hx_ge : (N : ℝ) + 2 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := by linarith
    let m : ℕ := Nat.floor x
    have hm_ge_N : N ≤ m := Nat.le_floor (by linarith)
    have hm_pos : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
    have hm1_ge_N : N ≤ m + 1 := by omega
    have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt_m1 : x < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one x
    have hp1 : pcMinus M.L0_fn M.pc m ≤ pcMinus M.L0_fn M.pc x := pcMinus_mono M hm_le_x
    have hp2 : pcMinus M.L0_fn M.pc x ≤ pcMinus M.L0_fn M.pc (m + 1 : ℕ) := pcMinus_mono M hx_lt_m1.le
    have hδm := M.delta_minus_pos m hm_pos
    have hδm1 := M.delta_minus_pos (m + 1) (by omega)
    have hp_pos_m : 0 < pcMinus M.L0_fn M.pc m := by unfold deltaMinus at hδm; linarith [hδm.2]
    have hp_lt_m1 : pcMinus M.L0_fn M.pc (m + 1 : ℕ) < M.pc := by
      unfold deltaMinus at hδm1; linarith [hδm1.1]
    have hL0_lo : M.L0_fn (pcMinus M.L0_fn M.pc m) ≤ M.L0_fn (pcMinus M.L0_fn M.pc x) :=
      L0_mono_below M hp_pos_m hp1 (lt_of_le_of_lt hp2 hp_lt_m1)
    have hL0_hi : M.L0_fn (pcMinus M.L0_fn M.pc x) ≤ M.L0_fn (pcMinus M.L0_fn M.pc (m + 1 : ℕ)) :=
      L0_mono_below M (lt_of_lt_of_le hp_pos_m hp1) hp2 hp_lt_m1
    have hNm := hN m hm_ge_N
    have hNm1 := hN (m + 1) hm1_ge_N
    rw [Real.dist_eq, abs_lt] at hNm hNm1
    have hm_p : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hm1_p : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hratio_lo : (1 - η' / 3) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) <
        (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) / x := by
      have hNm_lo : 1 - η' / 3 < (M.L0_fn (pcMinus M.L0_fn M.pc m) : ℝ) / (m : ℝ) := by linarith [hNm.1]
      have h1 : (1 - η' / 3) * (m : ℝ) < (M.L0_fn (pcMinus M.L0_fn M.pc m) : ℝ) :=
        (lt_div_iff₀ hm_p).mp hNm_lo
      have h2 : (1 - η' / 3) * (m : ℝ) < (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) :=
        h1.trans_le (by exact_mod_cast hL0_lo)
      calc (1 - η' / 3) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ))
          = ((1 - η' / 3) * (m : ℝ)) / ((m + 1 : ℕ) : ℝ) := by ring
        _ < (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) / ((m + 1 : ℕ) : ℝ) :=
            div_lt_div_of_pos_right h2 hm1_p
        _ ≤ (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) / x :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx_pos hx_lt_m1.le
    have hratio_hi : (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) / x <
        (1 + η' / 3) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hNm1_hi : (M.L0_fn (pcMinus M.L0_fn M.pc (m + 1 : ℕ)) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 + η' / 3 := by
        linarith [hNm1.2]
      have h1 : (M.L0_fn (pcMinus M.L0_fn M.pc (m + 1 : ℕ)) : ℝ) <
          (1 + η' / 3) * ((m + 1 : ℕ) : ℝ) := (div_lt_iff₀ hm1_p).mp hNm1_hi
      have h2 : (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) < (1 + η' / 3) * ((m + 1 : ℕ) : ℝ) :=
        lt_of_le_of_lt (by exact_mod_cast hL0_hi) h1
      calc (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) / x
          ≤ (M.L0_fn (pcMinus M.L0_fn M.pc x) : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_p hm_le_x
        _ < ((1 + η' / 3) * ((m + 1 : ℕ) : ℝ)) / (m : ℝ) := div_lt_div_of_pos_right h2 hm_p
        _ = (1 + η' / 3) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by ring
    have hm_large : 6 / η' ≤ (m : ℝ) := by
      have h6 : 6 / η' + 2 ≤ x := (le_max_right _ _).trans hx
      have hfl : x < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one x
      linarith
    have hinv_m : 1 / (m : ℝ) ≤ η' / 6 := by
      rw [div_le_div_iff₀ hm_p (by norm_num)]
      have := (div_le_iff₀ hη').mp hm_large
      linarith
    have hfac1 : 1 - η' / 6 ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hm1_p]
      push_cast
      have h1 : 1 ≤ (η' / 6) * (m : ℝ) := by
        have := (div_le_iff₀ hm_p).mp hinv_m; linarith
      nlinarith
    have hfac2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 + η' / 6 := by
      rw [div_le_iff₀ hm_p]
      push_cast
      have h1 : 1 ≤ (η' / 6) * (m : ℝ) := by
        have := (div_le_iff₀ hm_p).mp hinv_m; linarith
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith
  rw [Metric.tendsto_atTop]
  intro η hη
  let r : ℝ := t ^ (-1 / M.ν_minus)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht _
  let α : ℝ := min (1 / 2) (η / (2 * r))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_lt_one : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htL_lim : Tendsto (fun L : ℕ =>
      (M.L0_fn (pcMinus M.L0_fn M.pc (t * (L : ℝ))) : ℝ) /
      (M.L0_fn (pcMinus M.L0_fn M.pc (L : ℝ)) : ℝ)) atTop (𝓝 t) := by
    have h1 : Tendsto (fun L : ℕ =>
        (M.L0_fn (pcMinus M.L0_fn M.pc (t * (L : ℝ))) : ℝ) / (t * (L : ℝ))) atTop (𝓝 1) :=
      hL0_real_ratio.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht)
    have h2 : Tendsto (fun L : ℕ =>
        (M.L0_fn (pcMinus M.L0_fn M.pc (L : ℝ)) : ℝ) / (L : ℝ)) atTop (𝓝 1) :=
      proposition_1_2_ratio M
    have h3 : Tendsto (fun L : ℕ =>
        t * (((M.L0_fn (pcMinus M.L0_fn M.pc (t * (L : ℝ))) : ℝ) / (t * (L : ℝ))) /
        ((M.L0_fn (pcMinus M.L0_fn M.pc (L : ℝ)) : ℝ) / (L : ℝ)))) atTop (𝓝 t) := by
      simpa using (h1.div h2 one_ne_zero).const_mul t
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL_ne : (L : ℝ) ≠ 0 := by positivity
    field_simp [ht.ne', hL_ne]
  have hL0_rv : ∀ c > 0, Tendsto (fun L : ℕ =>
      (M.L0_fn (M.pc - c * deltaMinus M.L0_fn M.pc L) : ℝ) /
      (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ)) atTop (𝓝 (c ^ (-M.ν_minus))) := by
    intro c hc
    have hδ_pos_ev : ∀ᶠ L : ℕ in atTop, 0 < deltaMinus M.L0_fn M.pc L := by
      filter_upwards [eventually_ge_atTop 1] with L hL
      exact (M.delta_minus_pos L hL).1
    have hδ_nhds : Tendsto (fun L : ℕ => deltaMinus M.L0_fn M.pc L) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (deltaMinus_tendsto_zero M) hδ_pos_ev
    have hsv_seq : Tendsto (fun L : ℕ =>
        M.S_minus (deltaMinus M.L0_fn M.pc L * c) / M.S_minus (deltaMinus M.L0_fn M.pc L))
        atTop (𝓝 1) := (M.S_minus_sv.2 c hc).comp hδ_nhds
    have hlim := hsv_seq.const_mul (c ^ (-M.ν_minus))
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    have hsmall : ∀ᶠ L : ℕ in atTop, c * deltaMinus M.L0_fn M.pc L < M.pc :=
      ((deltaMinus_tendsto_zero M).const_mul c).eventually (by
        rw [mul_zero]; exact eventually_lt_nhds M.pc_pos)
    filter_upwards [eventually_ge_atTop 1, hsmall] with L hL hsm
    have hδ := M.delta_minus_pos L hL
    have hpc_eq : pcMinus M.L0_fn M.pc L = M.pc - deltaMinus M.L0_fn M.pc L := by
      unfold deltaMinus; ring
    rw [hpc_eq, M.L0_rep_minus (c * deltaMinus M.L0_fn M.pc L) (mul_pos hc hδ.1) hsm,
        M.L0_rep_minus (deltaMinus M.L0_fn M.pc L) hδ.1 hδ.2,
        Real.mul_rpow hc.le hδ.1.le, mul_comm c (deltaMinus M.L0_fn M.pc L)]
    have hdp : deltaMinus M.L0_fn M.pc L ^ (-M.ν_minus) ≠ 0 :=
      (Real.rpow_pos_of_pos hδ.1 _).ne'
    have hS1 : M.S_minus (deltaMinus M.L0_fn M.pc L) ≠ 0 := (M.S_minus_sv.1 _ hδ.1).ne'
    field_simp [hdp, hS1]
  have hc_hi_pow : ((1 + α) * r) ^ (-M.ν_minus) = (1 + α) ^ (-M.ν_minus) * t := by
    rw [Real.mul_rpow (by linarith) hr_pos.le]
    dsimp [r]
    rw [← Real.rpow_mul ht.le]
    have hne : M.ν_minus ≠ 0 := M.ν_minus_pos.ne'
    have hexp : -1 / M.ν_minus * -M.ν_minus = 1 := by field_simp [hne]
    rw [hexp, Real.rpow_one]
  have hc_hi_lt : ((1 + α) * r) ^ (-M.ν_minus) < t := by
    rw [hc_hi_pow]
    have h1 : (1 + α) ^ (-M.ν_minus) < 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) M.ν_minus_pos)
    nlinarith
  have hc_lo_pow : ((1 - α) * r) ^ (-M.ν_minus) = (1 - α) ^ (-M.ν_minus) * t := by
    rw [Real.mul_rpow (by linarith) hr_pos.le]
    dsimp [r]
    rw [← Real.rpow_mul ht.le]
    have hne : M.ν_minus ≠ 0 := M.ν_minus_pos.ne'
    have hexp : -1 / M.ν_minus * -M.ν_minus = 1 := by field_simp [hne]
    rw [hexp, Real.rpow_one]
  have hc_lo_gt : t < ((1 - α) * r) ^ (-M.ν_minus) := by
    rw [hc_lo_pow]
    have h1 : 1 < (1 - α) ^ (-M.ν_minus) := by
      rw [Real.rpow_neg (by linarith)]
      have hpos : 0 < (1 - α) ^ M.ν_minus := Real.rpow_pos_of_pos (by linarith) _
      have hlt1 : (1 - α) ^ M.ν_minus < 1 :=
        Real.rpow_lt_one (by linarith) (by linarith) M.ν_minus_pos
      exact one_lt_inv_iff₀.mpr ⟨hpos, hlt1⟩
    nlinarith
  have hev_hi := (hL0_rv ((1 + α) * r) (by positivity)).eventually
    (eventually_lt_nhds (by linarith : ((1 + α) * r) ^ (-M.ν_minus) < (t + ((1 + α) * r) ^ (-M.ν_minus)) / 2))
  have hev_t1 := htL_lim.eventually
    (eventually_gt_nhds (by linarith : (t + ((1 + α) * r) ^ (-M.ν_minus)) / 2 < t))
  have hev_lo := (hL0_rv ((1 - α) * r) (by nlinarith)).eventually
    (eventually_gt_nhds (by linarith : (t + ((1 - α) * r) ^ (-M.ν_minus)) / 2 < ((1 - α) * r) ^ (-M.ν_minus)))
  have hev_t2 := htL_lim.eventually
    (eventually_lt_nhds (by linarith : t < (t + ((1 - α) * r) ^ (-M.ν_minus)) / 2))
  have hev_small : ∀ᶠ L : ℕ in atTop,
      (1 + α) * r * deltaMinus M.L0_fn M.pc L < M.pc ∧
      1 ≤ t * (L : ℝ) := by
    have h1 := ((deltaMinus_tendsto_zero M).const_mul ((1 + α) * r)).eventually
      (by rw [mul_zero]; exact eventually_lt_nhds M.pc_pos)
    have h2 : ∀ᶠ L : ℕ in atTop, 1 / t ≤ (L : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1 / t))
    filter_upwards [h1, h2] with L h1 h2
    exact ⟨h1, by have := (div_le_iff₀ ht).mp h2; linarith⟩
  have hev_all := hev_hi.and (hev_t1.and (hev_lo.and (hev_t2.and (hev_small.and (eventually_ge_atTop 1)))))
  rcases Filter.eventually_atTop.mp hev_all with ⟨N, hN⟩
  refine ⟨N, fun L hL => ?_⟩
  rcases hN L hL with ⟨hhi, ht1, hlo, ht2, ⟨hsm, htL1⟩, hL1⟩
  have hδ := M.delta_minus_pos L hL1
  have hL0_pos : (0 : ℝ) < (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) := by
    have hpc_eq : pcMinus M.L0_fn M.pc L = M.pc - deltaMinus M.L0_fn M.pc L := by
      unfold deltaMinus; ring
    rw [hpc_eq, M.L0_rep_minus _ hδ.1 hδ.2]
    exact mul_pos (Real.rpow_pos_of_pos hδ.1 _) (M.S_minus_sv.1 _ hδ.1)
  have hpc_tL_lt : pcMinus M.L0_fn M.pc (t * (L : ℝ)) < M.pc := by
    let m : ℕ := Nat.ceil (t * (L : ℝ))
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) := htL1.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hle : pcMinus M.L0_fn M.pc (t * (L : ℝ)) ≤ pcMinus M.L0_fn M.pc m :=
      pcMinus_mono M (Nat.le_ceil _)
    have hδm := M.delta_minus_pos m hm1
    unfold deltaMinus at hδm
    linarith
  have hpc_tL_pos : 0 < pcMinus M.L0_fn M.pc (t * (L : ℝ)) := by
    have hle : pcMinus M.L0_fn M.pc (1 : ℕ) ≤ pcMinus M.L0_fn M.pc (t * (L : ℝ)) :=
      pcMinus_mono M (by simpa using htL1)
    have hδ1 := M.delta_minus_pos 1 le_rfl
    unfold deltaMinus at hδ1
    linarith
  have hupper_δ : deltaMinus M.L0_fn M.pc (t * (L : ℝ)) / deltaMinus M.L0_fn M.pc L < (1 + α) * r := by
    by_contra hge
    have hge' : (1 + α) * r * deltaMinus M.L0_fn M.pc L ≤ deltaMinus M.L0_fn M.pc (t * (L : ℝ)) :=
      (le_div_iff₀ hδ.1).mp (not_lt.mp hge)
    have hp_le : pcMinus M.L0_fn M.pc (t * (L : ℝ)) ≤
        M.pc - (1 + α) * r * deltaMinus M.L0_fn M.pc L := by
      have : deltaMinus M.L0_fn M.pc (t * (L : ℝ)) = M.pc - pcMinus M.L0_fn M.pc (t * (L : ℝ)) := rfl
      linarith
    have hpos_prod : 0 < (1 + α) * r * deltaMinus M.L0_fn M.pc L := by
      exact mul_pos (mul_pos (by linarith) hr_pos) hδ.1
    have hmono := L0_mono_below M hpc_tL_pos hp_le (by linarith)
    have hdiv := div_le_div_of_nonneg_right (show (M.L0_fn (pcMinus M.L0_fn M.pc (t * (L : ℝ))) : ℝ) ≤
        (M.L0_fn (M.pc - (1 + α) * r * deltaMinus M.L0_fn M.pc L) : ℝ) by exact_mod_cast hmono) hL0_pos.le
    linarith
  have hlower_δ : (1 - α) * r < deltaMinus M.L0_fn M.pc (t * (L : ℝ)) / deltaMinus M.L0_fn M.pc L := by
    by_contra hle
    have hle' : deltaMinus M.L0_fn M.pc (t * (L : ℝ)) ≤ (1 - α) * r * deltaMinus M.L0_fn M.pc L :=
      (div_le_iff₀ hδ.1).mp (not_lt.mp hle)
    have hp_le : M.pc - (1 - α) * r * deltaMinus M.L0_fn M.pc L ≤
        pcMinus M.L0_fn M.pc (t * (L : ℝ)) := by
      have : deltaMinus M.L0_fn M.pc (t * (L : ℝ)) = M.pc - pcMinus M.L0_fn M.pc (t * (L : ℝ)) := rfl
      linarith
    have hp_pos : 0 < M.pc - (1 - α) * r * deltaMinus M.L0_fn M.pc L := by
      have : (1 - α) * r * deltaMinus M.L0_fn M.pc L ≤ (1 + α) * r * deltaMinus M.L0_fn M.pc L := by
        nlinarith [hα_pos, hr_pos, hδ.1]
      linarith
    have hmono := L0_mono_below M hp_pos hp_le hpc_tL_lt
    have hdiv := div_le_div_of_nonneg_right (show (M.L0_fn (M.pc - (1 - α) * r * deltaMinus M.L0_fn M.pc L) : ℝ) ≤
        (M.L0_fn (pcMinus M.L0_fn M.pc (t * (L : ℝ))) : ℝ) by exact_mod_cast hmono) hL0_pos.le
    linarith
  have hαr : α * r ≤ η / 2 := by
    have : α ≤ η / (2 * r) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp this
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

end PercolationThreshold
