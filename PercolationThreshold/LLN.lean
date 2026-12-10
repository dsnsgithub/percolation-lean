import PercolationThreshold.Combinatorics

/-!
# Law of Large Numbers (Section 2: Theorem 1.3 & Corollary 2.1)

Formalizes Section 2 of Berlyand & Wehr (1997):
- **Theorem 1.3 (Eq. 1.2)**: For every `δ > 0`, `lim_{L → ∞} P[|p_c^{(L)} - p_c| > δ] = 0`.
- **Corollary 2.1 (Eq. 2.18)**: `lim_{L → ∞} E[p_c^{(L)}] = p_c` and `p_c^{(L)} - E[p_c^{(L)}] → 0`
  in probability.
-/

open scoped BigOperators Topology
open Filter Finset

namespace PercolationThreshold

/-- Helper: given `0 < a < b ≤ 1` and `n : ℕ` large enough that `1 / n < b - a`,
there exists `m ≤ n` with `a ≤ m / n < b`. -/
lemma exists_nat_div_mem_Ico {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hgap : (1 : ℝ) / (n : ℝ) < b - a) :
    ∃ m : ℕ, m ≤ n ∧ a ≤ (m : ℝ) / (n : ℝ) ∧ (m : ℝ) / (n : ℝ) < b := by
  let m : ℕ := Nat.ceil (a * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : a * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < a * (n : ℝ) + 1 := by
    have hnonneg : 0 ≤ a * (n : ℝ) := by positivity
    exact Nat.ceil_lt_add_one hnonneg
  have h1 : a ≤ (m : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hm_ge
  have h2 : (m : ℝ) / (n : ℝ) < b := by
    rw [div_lt_iff₀ hn_pos]
    have hgap' : 1 < (b - a) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hgap
    linarith
  have hm_le : m ≤ n := by
    have : (m : ℝ) < (n : ℝ) := by have hlt := (div_lt_iff₀ hn_pos).mp h2; nlinarith
    exact_mod_cast this.le
  exact ⟨m, hm_le, h1, h2⟩

/-- **Equation (2.1)**: Lower tail convergence `P[p_c^{(L)} < p_c - δ] → 0`. -/
theorem tendsto_prob_pcL_lt (F : PercolationFamily) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => probUnif (fun ω => pcL (F.Γ L) ω ≤ F.pc - δ)) atTop (𝓝 0) := by
  by_cases hbig : F.pc - δ < 0
  · apply tendsto_const_nhds.congr'
    filter_upwards with L
    symm
    have hzero : probUnif (fun ω => pcL (F.Γ L) ω ≤ F.pc - δ) = 0 := by
      unfold probUnif
      have hempty : @Finset.filter _ (fun ω => pcL (F.Γ L) ω ≤ F.pc - δ)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
        linarith [pcL_nonneg (F.Γ L) ω]
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hzero
  · have _ : 0 ≤ F.pc - δ := not_lt.mp hbig
    -- Shrink δ slightly if needed so that `p = pc - δ/2 > 0`
    let δ' : ℝ := min δ (F.pc / 2)
    have hδ' : 0 < δ' := lt_min hδ (by linarith [F.pc_pos])
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    let p : ℝ := F.pc - δ' / 2
    have hp0 : 0 < p := by dsimp [p, δ']; linarith [min_le_right δ (F.pc / 2), F.pc_pos]
    have hp1 : p < F.pc := by dsimp [p]; linarith
    have hp_lt_one : p < 1 := hp1.trans F.pc_lt_one
    have hcross : Tendsto (fun L => 2 * crossingProb (F.Γ L) p) atTop (𝓝 0) := by
      simpa using (F.crossing_subcritical p hp0 hp1).const_mul 2
    apply squeeze_zero' (Eventually.of_forall fun L => probUnif_nonneg _) _ hcross
    -- Eventually `n(L)` is large enough for Eq. (2.3) and `exp(-2 n (δ'/4)^2) ≤ 1/2`
    have hgap_ev : ∀ᶠ L in atTop, (1 : ℝ) / (F.n L : ℝ) < δ' / 4 := by
      have h1 : ∀ᶠ L in atTop, (4 / δ' : ℝ) < (F.n L : ℝ) :=
        F.n_tendsto.eventually (eventually_gt_atTop (4 / δ'))
      filter_upwards [h1] with L hL
      have hn : (0 : ℝ) < (F.n L : ℝ) := by exact_mod_cast F.n_pos L
      rw [div_lt_div_iff₀ hn (by positivity)]
      have := (div_lt_iff₀ hδ').mp hL
      linarith
    have hexp_ev : ∀ᶠ L in atTop, Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2) ≤ 1 / 2 := by
      have h1 : ∀ᶠ L in atTop, Real.log 2 / (2 * (δ' / 4) ^ 2) ≤ (F.n L : ℝ) :=
        F.n_tendsto.eventually (eventually_ge_atTop _)
      filter_upwards [h1] with L hL
      have hc : 0 < 2 * (δ' / 4) ^ 2 := by positivity
      have hle : Real.log 2 ≤ 2 * (F.n L : ℝ) * (δ' / 4) ^ 2 := by
        have := (div_le_iff₀ hc).mp hL
        linarith
      calc Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2)
          ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
    filter_upwards [hgap_ev, hexp_ev] with L hgap hexp
    have ha : 0 ≤ F.pc - δ' := by dsimp [δ']; linarith [min_le_right δ (F.pc / 2), F.pc_pos]
    have hb : F.pc - 3 * δ' / 4 ≤ 1 := by linarith [F.pc_lt_one]
    have hgap' : (1 : ℝ) / (F.n L : ℝ) < (F.pc - 3 * δ' / 4) - (F.pc - δ') := by linarith
    obtain ⟨m, hm_le, hm_ge, hm_lt⟩ := exists_nat_div_mem_Ico (F.n_pos L) ha hb hgap'
    have hn_pos : (0 : ℝ) < (F.n L : ℝ) := by exact_mod_cast F.n_pos L
    have hmn : (m : ℝ) ≤ (F.n L : ℝ) * (p - δ' / 4) := by
      have : (m : ℝ) / (F.n L : ℝ) ≤ p - δ' / 4 := by dsimp [p]; linarith
      linarith [(div_le_iff₀ hn_pos).mp this]
    have hmono : probUnif (fun ω => pcL (F.Γ L) ω ≤ F.pc - δ) ≤
        probUnif (fun ω => pcL (F.Γ L) ω ≤ (m : ℝ) / (F.n L : ℝ)) :=
      probUnif_mono fun ω hω => by linarith
    have hbound := tail_lower_upper_bound (F.n_pos L) hm_le (F.Γ L) hp0 hp_lt_one
      (by positivity : 0 < δ' / 4) hmn (by linarith)
    have hden : 1 / 2 ≤ 1 - Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2) := by linarith
    have hcp_nn : 0 ≤ crossingProb (F.Γ L) p := probBernoulli_nonneg hp0.le hp_lt_one.le _
    calc probUnif (fun ω => pcL (F.Γ L) ω ≤ F.pc - δ)
        ≤ probUnif (fun ω => pcL (F.Γ L) ω ≤ (m : ℝ) / (F.n L : ℝ)) := hmono
      _ ≤ crossingProb (F.Γ L) p / (1 - Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2)) := hbound
      _ ≤ crossingProb (F.Γ L) p / (1 / 2) := div_le_div_of_nonneg_left hcp_nn (by norm_num) hden
      _ = 2 * crossingProb (F.Γ L) p := by ring

/-- **Equation (2.2)**: Upper tail convergence `P[p_c^{(L)} > p_c + δ] → 0`. -/
theorem tendsto_prob_pcL_gt (F : PercolationFamily) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => probUnif (fun ω => F.pc + δ < pcL (F.Γ L) ω)) atTop (𝓝 0) := by
  by_cases hbig : 1 ≤ F.pc + δ
  · apply tendsto_const_nhds.congr'
    filter_upwards with L
    symm
    unfold probUnif
    have hempty : @Finset.filter _ (fun ω => F.pc + δ < pcL (F.Γ L) ω)
        (Classical.decPred _) Finset.univ = ∅ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
      linarith [pcL_le_one (F.Γ L) ω]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  · have _ : F.pc + δ < 1 := not_le.mp hbig
    let δ' : ℝ := min δ ((1 - F.pc) / 2)
    have hδ' : 0 < δ' := lt_min hδ (by linarith [F.pc_lt_one])
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    let p : ℝ := F.pc + δ' / 2
    have hp0 : 0 < p := by dsimp [p]; linarith [F.pc_pos]
    have hp_gt : F.pc < p := by dsimp [p]; linarith
    have hp1 : p < 1 := by dsimp [p, δ']; linarith [min_le_right δ ((1 - F.pc) / 2), F.pc_lt_one]
    have hcross : Tendsto (fun L => 2 * (1 - crossingProb (F.Γ L) p)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun L => 1 - crossingProb (F.Γ L) p) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (F.crossing_supercritical p hp_gt hp1)
      rw [sub_self] at hsub
      simpa using hsub.const_mul 2
    apply squeeze_zero' (Eventually.of_forall fun L => probUnif_nonneg _) _ hcross
    have hgap_ev : ∀ᶠ L in atTop, (1 : ℝ) / (F.n L : ℝ) < δ' / 4 := by
      have h1 : ∀ᶠ L in atTop, (4 / δ' : ℝ) < (F.n L : ℝ) :=
        F.n_tendsto.eventually (eventually_gt_atTop (4 / δ'))
      filter_upwards [h1] with L hL
      have hn : (0 : ℝ) < (F.n L : ℝ) := by exact_mod_cast F.n_pos L
      rw [div_lt_div_iff₀ hn (by positivity)]
      have := (div_lt_iff₀ hδ').mp hL
      linarith
    have hexp_ev : ∀ᶠ L in atTop, Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2) ≤ 1 / 2 := by
      have h1 : ∀ᶠ L in atTop, Real.log 2 / (2 * (δ' / 4) ^ 2) ≤ (F.n L : ℝ) :=
        F.n_tendsto.eventually (eventually_ge_atTop _)
      filter_upwards [h1] with L hL
      have hc : 0 < 2 * (δ' / 4) ^ 2 := by positivity
      have hle : Real.log 2 ≤ 2 * (F.n L : ℝ) * (δ' / 4) ^ 2 := by
        have := (div_le_iff₀ hc).mp hL
        linarith
      calc Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2)
          ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
    filter_upwards [hgap_ev, hexp_ev] with L hgap hexp
    have ha : 0 ≤ F.pc + 3 * δ' / 4 := by linarith [F.pc_pos]
    have hb : F.pc + δ' ≤ 1 := by dsimp [δ']; linarith [min_le_right δ ((1 - F.pc) / 2), F.pc_lt_one]
    have hgap' : (1 : ℝ) / (F.n L : ℝ) < (F.pc + δ') - (F.pc + 3 * δ' / 4) := by linarith
    obtain ⟨m, hm_le, hm_ge, hm_lt⟩ := exists_nat_div_mem_Ico (F.n_pos L) ha hb hgap'
    have hn_pos : (0 : ℝ) < (F.n L : ℝ) := by exact_mod_cast F.n_pos L
    have hmn : (F.n L : ℝ) * (p + δ' / 4) ≤ (m : ℝ) := by
      have : p + δ' / 4 ≤ (m : ℝ) / (F.n L : ℝ) := by dsimp [p]; linarith
      linarith [(le_div_iff₀ hn_pos).mp this]
    have hmono : probUnif (fun ω => F.pc + δ < pcL (F.Γ L) ω) ≤
        probUnif (fun ω => (m : ℝ) / (F.n L : ℝ) < pcL (F.Γ L) ω) :=
      probUnif_mono fun ω hω => by linarith
    have hbound := tail_upper_upper_bound (F.n_pos L) hm_le (F.Γ L) hp0 hp1
      (by positivity : 0 < δ' / 4) hmn (by linarith)
    have hden : 1 / 2 ≤ 1 - Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2) := by linarith
    have hcp_nn : 0 ≤ 1 - crossingProb (F.Γ L) p := by
      unfold crossingProb
      rw [← probBernoulli_compl]
      exact probBernoulli_nonneg hp0.le hp1.le _
    calc probUnif (fun ω => F.pc + δ < pcL (F.Γ L) ω)
        ≤ probUnif (fun ω => (m : ℝ) / (F.n L : ℝ) < pcL (F.Γ L) ω) := hmono
      _ ≤ (1 - crossingProb (F.Γ L) p) / (1 - Real.exp (-2 * (F.n L : ℝ) * (δ' / 4) ^ 2)) := hbound
      _ ≤ (1 - crossingProb (F.Γ L) p) / (1 / 2) := div_le_div_of_nonneg_left hcp_nn (by norm_num) hden
      _ = 2 * (1 - crossingProb (F.Γ L) p) := by ring

/-- **Theorem 1.3 (Eq. 1.2)**: For every `δ > 0`, `p_c^{(L)}` converges in probability to `p_c`:
`lim_{L → ∞} P[|p_c^{(L)} - p_c| > δ] = 0`. -/
theorem theorem_1_3 (F : PercolationFamily) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L => probUnif (fun ω => δ < |pcL (F.Γ L) ω - F.pc|)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun L =>
      probUnif (fun ω => pcL (F.Γ L) ω ≤ F.pc - δ) +
      probUnif (fun ω => F.pc + δ < pcL (F.Γ L) ω)) atTop (𝓝 (0 + 0)) :=
    (tendsto_prob_pcL_lt F hδ).add (tendsto_prob_pcL_gt F hδ)
  rw [add_zero] at hsum
  apply squeeze_zero (fun L => probUnif_nonneg _) _ hsum
  intro L
  calc probUnif (fun ω => δ < |pcL (F.Γ L) ω - F.pc|)
      ≤ probUnif (fun ω => pcL (F.Γ L) ω ≤ F.pc - δ ∨ F.pc + δ < pcL (F.Γ L) ω) := by
        apply probUnif_mono
        intro ω hω
        rw [lt_abs] at hω
        rcases hω with h | h
        · right; linarith
        · left; linarith
    _ ≤ _ := probUnif_union_le _ _

/-! ### Corollary 2.1: Convergence of expectations and centered LLN -/

lemma expUnif_const {n : ℕ} (c : ℝ) :
    expUnif (n := n) (fun _ => c) = c := by
  unfold expUnif
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp [hpos]

lemma expUnif_sub {n : ℕ} (X Y : Equiv.Perm (Fin n) → ℝ) :
    expUnif (fun ω => X ω - Y ω) = expUnif X - expUnif Y := by
  unfold expUnif
  rw [Finset.sum_sub_distrib, sub_div]

lemma abs_expUnif_le {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) :
    |expUnif X| ≤ expUnif (fun ω => |X ω|) := by
  unfold expUnif
  have hden : (0 : ℝ) ≤ ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hden]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hden

/-- **Equation (2.18)**: `lim_{L → ∞} E[p_c^{(L)}] = p_c`. -/
theorem tendsto_expUnif_pcL (F : PercolationFamily) :
    Tendsto (fun L => expUnif (pcL (F.Γ L))) atTop (𝓝 F.pc) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := by positivity
  have hlln := Metric.tendsto_atTop.mp (theorem_1_3 F η hη) (ε / 2) (by positivity)
  rcases hlln with ⟨N, hN⟩
  refine ⟨N, fun L hL => ?_⟩
  rw [Real.dist_eq]
  have htail : probUnif (fun ω => η < |pcL (F.Γ L) ω - F.pc|) < ε / 2 := by
    have h := hN L hL
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probUnif_nonneg _)] at h
    exact h
  -- `|E[p_c^{(L)}] - p_c| ≤ E[|p_c^{(L)} - p_c|] ≤ P[|p_c^{(L)} - p_c| > η] + η`
  have hbound : |expUnif (pcL (F.Γ L)) - F.pc| ≤
      probUnif (fun ω => η < |pcL (F.Γ L) ω - F.pc|) + η := by
    have hsub_eq : expUnif (pcL (F.Γ L)) - F.pc =
        expUnif (fun ω => pcL (F.Γ L) ω - F.pc) := by
      rw [expUnif_sub, expUnif_const]
    rw [hsub_eq]
    refine (abs_expUnif_le _).trans ?_
    unfold expUnif probUnif
    have hden_pos : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin (F.n L))) : ℕ) : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast Nat.factorial_pos (F.n L)
    let S := @Finset.filter _ (fun ω => η < |pcL (F.Γ L) ω - F.pc|)
      (Classical.decPred _) Finset.univ
    have hsum_le : ∑ ω : Equiv.Perm (Fin (F.n L)), |pcL (F.Γ L) ω - F.pc| ≤
        (S.card : ℝ) + η * ((Fintype.card (Equiv.Perm (Fin (F.n L))) : ℕ) : ℝ) := by
      have hpt : ∀ ω : Equiv.Perm (Fin (F.n L)),
          |pcL (F.Γ L) ω - F.pc| ≤ (if ω ∈ S then (1 : ℝ) else 0) + η := by
        intro ω
        by_cases hω : ω ∈ S
        · simp only [hω, ↓reduceIte]
          have h0 := pcL_nonneg (F.Γ L) ω
          have h1 := pcL_le_one (F.Γ L) ω
          have habs : |pcL (F.Γ L) ω - F.pc| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [F.pc_pos, F.pc_lt_one]
          linarith
        · simp only [hω, ↓reduceIte, zero_add]
          simp only [S, mem_filter, mem_univ, true_and, not_lt] at hω
          exact hω
      calc ∑ ω : Equiv.Perm (Fin (F.n L)), |pcL (F.Γ L) ω - F.pc|
          ≤ ∑ ω : Equiv.Perm (Fin (F.n L)), ((if ω ∈ S then (1 : ℝ) else 0) + η) :=
            Finset.sum_le_sum fun ω _ => hpt ω
        _ = (∑ ω : Equiv.Perm (Fin (F.n L)), if ω ∈ S then (1 : ℝ) else 0) +
            ∑ _ω : Equiv.Perm (Fin (F.n L)), η := Finset.sum_add_distrib
        _ = (S.card : ℝ) + η * ((Fintype.card (Equiv.Perm (Fin (F.n L))) : ℕ) : ℝ) := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [div_le_iff₀ hden_pos]
    have hmul : ((S.card : ℝ) / ((Fintype.card (Equiv.Perm (Fin (F.n L))) : ℕ) : ℝ) + η) *
        ((Fintype.card (Equiv.Perm (Fin (F.n L))) : ℕ) : ℝ) =
        (S.card : ℝ) + η * ((Fintype.card (Equiv.Perm (Fin (F.n L))) : ℕ) : ℝ) := by
      field_simp [hden_pos.ne']
    exact hsum_le.trans (le_of_eq hmul.symm)
  dsimp [η] at hbound; linarith

/-- **Corollary 2.1**: `p_c^{(L)} - E[p_c^{(L)}]` converges to `0` in probability,
and `E[p_c^{(L)}] → p_c`. -/
theorem corollary_2_1 (F : PercolationFamily) :
    Tendsto (fun L => expUnif (pcL (F.Γ L))) atTop (𝓝 F.pc) ∧
    ∀ δ > 0, Tendsto (fun L =>
      probUnif (fun ω => δ < |pcL (F.Γ L) ω - expUnif (pcL (F.Γ L))|)) atTop (𝓝 0) := by
  refine ⟨tendsto_expUnif_pcL F, fun δ hδ => ?_⟩
  have hmean := Metric.tendsto_atTop.mp (tendsto_expUnif_pcL F) (δ / 2) (by positivity)
  rcases hmean with ⟨N, hN⟩
  have hlln := theorem_1_3 F (δ / 2) (by positivity)
  apply squeeze_zero' (Eventually.of_forall fun L => probUnif_nonneg _) _ hlln
  filter_upwards [eventually_ge_atTop N] with L hL
  apply probUnif_mono
  intro ω hω
  have hm := hN L hL
  rw [Real.dist_eq] at hm
  have htri : |pcL (F.Γ L) ω - expUnif (pcL (F.Γ L))| ≤
      |pcL (F.Γ L) ω - F.pc| + |expUnif (pcL (F.Γ L)) - F.pc| := by
    have : pcL (F.Γ L) ω - expUnif (pcL (F.Γ L)) =
        (pcL (F.Γ L) ω - F.pc) - (expUnif (pcL (F.Γ L)) - F.pc) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

end PercolationThreshold
