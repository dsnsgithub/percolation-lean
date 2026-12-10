import PercolationThreshold.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite-Volume Combinatorics and Large Deviation Bounds (Sections 2 & 3)

Proves the exact combinatorial identities and exponential large deviation bounds
from Sections 2 and 3 of Berlyand & Wehr (1997):
- Equation (2.4): `P[p_c^{(L)} ≤ m/n] = #(A_m ∩ Γ) / #(A_m)`
- Equation (2.5): `P[p_c^{(L)} ≤ m/n] = P_p[Γ | A_m]`
- Equation (2.7): Monotonicity `P_p[Γ | A_{i-1}] ≤ P_p[Γ | A_i]` for increasing events
- Equations (2.6) & (3.5): `P_p[Γ | Ã_m] ≤ P_p[Γ | A_m] ≤ P_p[Γ | Ā_m]`
- Equations (2.9) & (3.7): Exponential Hoeffding bounds on `P_p[Ā_m]` and `P_p[Ã_m]`
- Equations (2.10), (3.8), & (3.14): Upper and lower bounds on tail probabilities of `p_c^{(L)}`
-/

open scoped BigOperators
open Finset

namespace PercolationThreshold

/-! ### Basic properties of `initialBonds`, `ic`, `pcL`, `probUnif`, `probBernoulli` -/

lemma initialBonds_zero {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    initialBonds ω 0 = ∅ := by
  simp [initialBonds]

lemma initialBonds_mono {n : ℕ} (ω : Equiv.Perm (Fin n)) {i j : ℕ} (hij : i ≤ j) :
    initialBonds ω i ⊆ initialBonds ω j := by
  intro x hx
  simp only [initialBonds, mem_image, mem_filter, mem_univ, true_and] at hx ⊢
  rcases hx with ⟨k, hk, rfl⟩
  exact ⟨k, lt_of_lt_of_le hk hij, rfl⟩

lemma initialBonds_card {n : ℕ} (ω : Equiv.Perm (Fin n)) {m : ℕ} (hm : m ≤ n) :
    (initialBonds ω m).card = m := by
  unfold initialBonds
  rw [Finset.card_image_of_injective _ ω.injective]
  have h : (Finset.univ.filter (fun j : Fin n => j.val < m)).card =
      (Finset.range m).card := by
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk hm⟩, by simp [hk], rfl⟩
  rw [h, Finset.card_range]

lemma ic_pos {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) :
    0 < ic Γ ω := by
  by_contra h
  have h0 : ic Γ ω = 0 := by omega
  have hspec := Nat.find_spec (exists_crossing_step Γ ω)
  change Γ.event (initialBonds ω (ic Γ ω)) at hspec
  rw [h0, initialBonds_zero] at hspec
  exact Γ.not_empty hspec

lemma ic_le_n {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) :
    ic Γ ω ≤ n := by
  unfold ic
  apply Nat.find_le
  rw [initialBonds_eq_univ]
  exact Γ.univ_mem

lemma ic_le_iff {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) (m : ℕ) :
    ic Γ ω ≤ m ↔ Γ.event (initialBonds ω m) := by
  constructor
  · intro h
    have hspec : Γ.event (initialBonds ω (ic Γ ω)) := Nat.find_spec (exists_crossing_step Γ ω)
    exact Γ.mono (initialBonds_mono ω h) hspec
  · intro h
    exact Nat.find_le h

lemma pcL_nonneg {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) :
    0 ≤ pcL Γ ω := by
  unfold pcL
  positivity

lemma pcL_le_one {n : ℕ} (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n)) :
    pcL Γ ω ≤ 1 := by
  unfold pcL
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by positivity)]
    exact_mod_cast ic_le_n Γ ω

lemma pcL_le_div_iff {n : ℕ} (hn : 0 < n) (Γ : IncreasingEvent n) (ω : Equiv.Perm (Fin n))
    (m : ℕ) :
    pcL Γ ω ≤ (m : ℝ) / (n : ℝ) ↔ Γ.event (initialBonds ω m) := by
  unfold pcL
  rw [div_le_div_iff_of_pos_right (by positivity)]
  norm_cast
  exact ic_le_iff Γ ω m

lemma probUnif_nonneg {n : ℕ} (E : Equiv.Perm (Fin n) → Prop) :
    0 ≤ probUnif E := by
  unfold probUnif
  positivity

lemma probUnif_le_one {n : ℕ} (E : Equiv.Perm (Fin n) → Prop) :
    probUnif E ≤ 1 := by
  unfold probUnif
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_pos n
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ _

lemma probUnif_mono {n : ℕ} {E₁ E₂ : Equiv.Perm (Fin n) → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    probUnif E₁ ≤ probUnif E₂ := by
  unfold probUnif
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : @Finset.filter _ E₁ (Classical.decPred E₁) Finset.univ ⊆
      @Finset.filter _ E₂ (Classical.decPred E₂) Finset.univ := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact h ω hω
  exact_mod_cast Finset.card_le_card hsub

lemma probUnif_compl {n : ℕ} (E : Equiv.Perm (Fin n) → Prop) :
    probUnif (fun ω => ¬ E ω) = 1 - probUnif E := by
  unfold probUnif
  have hpos : ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast (Nat.factorial_pos n).ne'
  let s1 := @Finset.filter _ E (Classical.decPred E) Finset.univ
  let s2 := @Finset.filter _ (fun ω => ¬ E ω) (Classical.decPred _) Finset.univ
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [s1, s2, mem_filter, mem_univ, true_and] at h1 h2
    exact h2 h1
  have hunion : s1 ∪ s2 = Finset.univ := by
    ext ω
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em (E ω)
  have hsum : s1.card + s2.card = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsumR : (s1.card : ℝ) + (s2.card : ℝ) = ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  change (s2.card : ℝ) / _ = 1 - (s1.card : ℝ) / _
  field_simp [hpos]
  linarith

lemma probUnif_union_le {n : ℕ} (E₁ E₂ : Equiv.Perm (Fin n) → Prop) :
    probUnif (fun ω => E₁ ω ∨ E₂ ω) ≤ probUnif E₁ + probUnif E₂ := by
  unfold probUnif
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let sU := @Finset.filter _ (fun ω => E₁ ω ∨ E₂ ω) (Classical.decPred _) Finset.univ
  let s1 := @Finset.filter _ E₁ (Classical.decPred E₁) Finset.univ
  let s2 := @Finset.filter _ E₂ (Classical.decPred E₂) Finset.univ
  have hsub : sU ⊆ s1 ∪ s2 := by
    intro ω hω
    simp only [sU, s1, s2, mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    exact hω
  have hc : sU.card ≤ s1.card + s2.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change (sU.card : ℝ) ≤ (s1.card : ℝ) + (s2.card : ℝ)
  exact_mod_cast hc

/-! ### Equation (2.4): Fiber symmetry on `Equiv.Perm (Fin n)` -/

/-- Any two subsets of `Fin n` of the same cardinality are related by a permutation of `Fin n`. -/
lemma exists_perm_image_eq {n : ℕ} (s₁ s₂ : Finset (Fin n)) (hcard : s₁.card = s₂.card) :
    ∃ σ : Equiv.Perm (Fin n), s₁.image σ = s₂ := by
  have hc1 : Fintype.card {x // x ∈ s₁} = Fintype.card {x // x ∈ s₂} := by
    simpa [Fintype.card_coe] using hcard
  have hc2 : Fintype.card {x // x ∉ s₁} = Fintype.card {x // x ∉ s₂} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin n => x ∈ s₁)
    have h2 := Fintype.card_subtype_compl (fun x : Fin n => x ∈ s₂)
    simp only [Fintype.card_coe] at h1 h2
    omega
  obtain ⟨e₁⟩ := Fintype.truncEquivOfCardEq hc1
  obtain ⟨e₂⟩ := Fintype.truncEquivOfCardEq hc2
  classical
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s₂)))
  refine ⟨σ, ?_⟩
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : σ x = (e₁ ⟨x, hx⟩ : Fin n) := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [this]
    exact (e₁ ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩ : Fin n), (e₁.symm ⟨y, hy⟩).2, ?_⟩
    have hx : (e₁.symm ⟨y, hy⟩ : Fin n) ∈ s₁ := (e₁.symm ⟨y, hy⟩).2
    simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]

lemma initialBonds_mul {n : ℕ} (σ ω : Equiv.Perm (Fin n)) (m : ℕ) :
    initialBonds (σ * ω) m = (initialBonds ω m).image σ := by
  unfold initialBonds
  rw [Finset.image_image]
  rfl

/-- All fibers `{ω : Equiv.Perm (Fin n) | initialBonds ω m = s}` for `s.card = m` have the
exact same cardinality. -/
lemma card_fiber_initialBonds_eq {n m : ℕ} (s₁ s₂ : Finset (Fin n))
    (h₁ : s₁.card = m) (h₂ : s₂.card = m) :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => initialBonds ω m = s₁)).card =
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => initialBonds ω m = s₂)).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq s₁ s₂ (h₁.trans h₂.symm)
  apply Finset.card_bij (fun ω _ => σ * ω)
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    rw [initialBonds_mul, hω, hσ]
  · intro ω₁ _ ω₂ _ h
    exact mul_left_cancel h
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    refine ⟨σ⁻¹ * ω, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [initialBonds_mul, hω, ← hσ, Finset.image_image]
    simp

/-- **Equation (2.4)**: For any event `E` on bond configurations and `m ≤ n`,
`P[initialBonds ω m ∈ E] = #(A_m ∩ E) / #(A_m)`. -/
theorem probUnif_initialBonds_eq_ratio {n m : ℕ} (hm : m ≤ n)
    (E : Finset (Fin n) → Prop) [DecidablePred E] :
    probUnif (fun ω => E (initialBonds ω m)) =
      ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s)).card : ℝ) /
      ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = m)).card : ℝ) := by
  let s₀ : Finset (Fin n) := initialBonds (1 : Equiv.Perm (Fin n)) m
  have hs₀ : s₀.card = m := initialBonds_card 1 hm
  let c : ℕ := (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => initialBonds ω m = s₀)).card
  have hc_pos : 0 < c := by
    apply Finset.card_pos.mpr
    exact ⟨1, by simp [s₀]⟩
  have hnum : (@Finset.filter _ (fun ω : Equiv.Perm (Fin n) => E (initialBonds ω m))
        (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s)).card * c := by
    have hbij : @Finset.filter _ (fun ω : Equiv.Perm (Fin n) => E (initialBonds ω m))
          (Classical.decPred _) Finset.univ =
        (Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s)).biUnion
          (fun s => Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => initialBonds ω m = s)) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro hE
        exact ⟨initialBonds ω m, ⟨initialBonds_card ω hm, hE⟩, rfl⟩
      · rintro ⟨s, ⟨_, hE⟩, rfl⟩
        exact hE
    rw [hbij, Finset.card_biUnion]
    · calc ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s),
            (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => initialBonds ω m = s)).card
          = ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s), c := by
            apply Finset.sum_congr rfl
            intro s hs
            simp only [mem_filter, mem_univ, true_and] at hs
            exact card_fiber_initialBonds_eq s s₀ hs.1 hs₀
        _ = _ := by simp
    · intro s₁ _ s₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  have hden : Fintype.card (Equiv.Perm (Fin n)) =
      (Finset.univ.filter (fun s : Finset (Fin n) => s.card = m)).card * c := by
    have hbij : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
        (Finset.univ.filter (fun s : Finset (Fin n) => s.card = m)).biUnion
          (fun s => Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => initialBonds ω m = s)) := by
      ext ω
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      exact ⟨initialBonds ω m, initialBonds_card ω hm, rfl⟩
    rw [← Finset.card_univ, hbij, Finset.card_biUnion]
    · calc ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = m),
            (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => initialBonds ω m = s)).card
          = ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = m), c := by
            apply Finset.sum_congr rfl
            intro s hs
            simp only [mem_filter, mem_univ, true_and] at hs
            exact card_fiber_initialBonds_eq s s₀ hs hs₀
        _ = _ := by simp
    · intro s₁ _ s₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  unfold probUnif
  rw [hnum, hden]
  push_cast
  have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  rw [mul_div_mul_right _ _ hc_ne]

/-- **Equation (2.4)** specialized to `p_c^{(L)} ≤ m / n`. -/
theorem probUnif_pcL_le_eq_ratio {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Γ : IncreasingEvent n) :
    probUnif (fun ω => pcL Γ ω ≤ (m : ℝ) / (n : ℝ)) =
      ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ Γ.event s)).card : ℝ) /
      ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = m)).card : ℝ) := by
  have heq : (fun ω => pcL Γ ω ≤ (m : ℝ) / (n : ℝ)) = (fun ω => Γ.event (initialBonds ω m)) := by
    ext ω; exact pcL_le_div_iff hn Γ ω m
  rw [heq]
  exact probUnif_initialBonds_eq_ratio hm Γ.event

/-! ### Equation (2.5): Equivalence with Bernoulli conditional probability `P_p[E | A_m]` -/

lemma probBernoulli_exact_eq {n m : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) [DecidablePred E] :
    probBernoulli p (fun s => E s ∧ eventExact m s) =
      ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s)).card : ℝ) *
      (p ^ m * (1 - p) ^ (n - m)) := by
  unfold probBernoulli eventExact
  have hflt : @Finset.filter _ (fun s : Finset (Fin n) => E s ∧ s.card = m)
        (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s) := by
    ext s; simp [and_comm]
  rw [hflt]
  calc ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s),
        p ^ s.card * (1 - p) ^ (n - s.card)
      = ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ E s),
        (p ^ m * (1 - p) ^ (n - m)) := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        rw [hs.1]
    _ = _ := by simp

lemma card_eventExact {n m : ℕ} :
    (Finset.univ.filter (fun s : Finset (Fin n) => s.card = m)).card = n.choose m := by
  have h : Finset.univ.filter (fun s : Finset (Fin n) => s.card = m) =
      Finset.powersetCard m (Finset.univ : Finset (Fin n)) := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma probBernoulli_eventExact {n m : ℕ} (p : ℝ) :
    probBernoulli p (eventExact (n := n) m) =
      (n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - m)) := by
  have h := probBernoulli_exact_eq (n := n) (m := m) p (fun _ => True)
  have heq : (fun s : Finset (Fin n) => True ∧ eventExact m s) = eventExact (n := n) m := by
    ext s; simp
  rw [heq] at h
  rw [h, ← card_eventExact]
  congr 3
  ext s
  simp

/-- **Equation (2.5)**: For any `p ∈ (0, 1)` and `m ≤ n`,
`P[p_c^{(L)} ≤ m/n] = P_p[Γ ∩ A_m] / P_p[A_m]`. -/
theorem probUnif_pcL_le_eq_cond_bernoulli {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (Γ : IncreasingEvent n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    probUnif (fun ω => pcL Γ ω ≤ (m : ℝ) / (n : ℝ)) =
      probBernoulli p (fun s => Γ.event s ∧ eventExact m s) /
      probBernoulli p (eventExact (n := n) m) := by
  rw [probUnif_pcL_le_eq_ratio hn hm Γ, probBernoulli_exact_eq, probBernoulli_eventExact,
      card_eventExact]
  have hw : p ^ m * (1 - p) ^ (n - m) ≠ 0 := by
    have h1 : 0 < p ^ m := pow_pos hp0 m
    have h2 : 0 < (1 - p) ^ (n - m) := pow_pos (by linarith) (n - m)
    exact (mul_pos h1 h2).ne'
  rw [mul_div_mul_right _ _ hw]

/-! ### Equations (2.7), (2.6), and (3.5): Monotonicity of conditional probabilities -/

/-- Double-counting inequality for increasing events:
`(n - i + 1) * #(Γ ∩ A_{i-1}) ≤ i * #(Γ ∩ A_i)`. -/
lemma card_increasing_step {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (Γ : IncreasingEvent n) :
    (n - i + 1) * (Finset.univ.filter (fun s : Finset (Fin n) => s.card = i - 1 ∧ Γ.event s)).card ≤
    i * (Finset.univ.filter (fun s : Finset (Fin n) => s.card = i ∧ Γ.event s)).card := by
  let S₁ := Finset.univ.filter (fun s : Finset (Fin n) => s.card = i - 1 ∧ Γ.event s)
  let S₂ := Finset.univ.filter (fun s : Finset (Fin n) => s.card = i ∧ Γ.event s)
  let P₁ := S₁.biUnion (fun s => (Finset.univ \ s).image (fun e => (s, e)))
  let P₂ := S₂.biUnion (fun t => t.image (fun e => (t, e)))
  have hcard1 : P₁.card = (n - i + 1) * S₁.card := by
    rw [Finset.card_biUnion]
    · calc ∑ s ∈ S₁, ((Finset.univ \ s).image (fun e => (s, e))).card
          = ∑ _s ∈ S₁, (n - i + 1) := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            simp only [S₁, mem_filter, mem_univ, true_and] at hs
            omega
        _ = (n - i + 1) * S₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro s₁ _ s₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hcard2 : P₂.card = i * S₂.card := by
    rw [Finset.card_biUnion]
    · calc ∑ t ∈ S₂, (t.image (fun e => (t, e))).card
          = ∑ _t ∈ S₂, i := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
            simp only [S₂, mem_filter, mem_univ, true_and] at ht
            exact ht.1
        _ = i * S₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro t₁ _ t₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hinj : P₁.card ≤ P₂.card := by
    apply Finset.card_le_card_of_injOn (fun x => (insert x.2 x.1, x.2))
    · intro x hx
      have hx' : x ∈ S₁.biUnion (fun s => (Finset.univ \ s).image (fun e => (s, e))) := hx
      rw [Finset.mem_biUnion] at hx'
      rcases hx' with ⟨s, hs, hx2⟩
      rw [Finset.mem_image] at hx2
      rcases hx2 with ⟨e, he, rfl⟩
      rw [Finset.mem_sdiff] at he
      simp only [S₁, mem_filter, mem_univ, true_and] at hs
      change (insert e s, e) ∈ S₂.biUnion (fun t => t.image (fun e => (t, e)))
      rw [Finset.mem_biUnion]
      refine ⟨insert e s, ?_, ?_⟩
      · simp only [S₂, mem_filter, mem_univ, true_and]
        refine ⟨?_, Γ.mono (Finset.subset_insert e s) hs.2⟩
        rw [Finset.card_insert_of_notMem he.2, hs.1]
        omega
      · rw [Finset.mem_image]
        exact ⟨e, Finset.mem_insert_self e s, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ S₁.biUnion (fun s => (Finset.univ \ s).image (fun e => (s, e))) := hx₁
      have hx₂' : x₂ ∈ S₁.biUnion (fun s => (Finset.univ \ s).image (fun e => (s, e))) := hx₂
      rw [Finset.mem_biUnion] at hx₁' hx₂'
      rcases hx₁' with ⟨s₁, _, h₁⟩
      rcases hx₂' with ⟨s₂, _, h₂⟩
      rw [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨e₁, he₁, rfl⟩
      rcases h₂ with ⟨e₂, he₂, rfl⟩
      rw [Finset.mem_sdiff] at he₁ he₂
      have he : e₁ = e₂ := (Prod.mk.inj heq).2
      subst he
      have hins : insert e₁ s₁ = insert e₁ s₂ := (Prod.mk.inj heq).1
      have hs : s₁ = s₂ := by
        have := congrArg (fun t => t.erase e₁) hins
        simpa [Finset.erase_insert he₁.2, Finset.erase_insert he₂.2] using this
      rw [hs]
  change (n - i + 1) * S₁.card ≤ i * S₂.card
  omega

/-- **Equation (2.7)**: `P_p[Γ | A_{i-1}] ≤ P_p[Γ | A_i]` (stated via exact cardinality ratios). -/
theorem ratio_increasing_mono {n : ℕ} (Γ : IncreasingEvent n) {i j : ℕ}
    (hij : i ≤ j) (hjn : j ≤ n) :
    ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = i ∧ Γ.event s)).card : ℝ) /
    (n.choose i : ℝ) ≤
    ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = j ∧ Γ.event s)).card : ℝ) /
    (n.choose j : ℝ) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hk1 : k + 1 ≤ n := hjn
      have hkn : k ≤ n := Nat.le_of_succ_le hk1
      calc _ ≤ ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = k ∧ Γ.event s)).card : ℝ) /
              (n.choose k : ℝ) := ih hik hkn
        _ ≤ _ := by
          have hstep := card_increasing_step (n := n) (i := k + 1) (Nat.succ_pos k) hk1 Γ
          have hnk_eq : n - (k + 1) + 1 = n - k := by omega
          rw [hnk_eq, Nat.add_sub_cancel] at hstep
          have hchoose : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
            have h1 := Nat.choose_succ_right_eq n k
            linarith
          have hc1 : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
          have hc2 : (0 : ℝ) < (n.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk1
          rw [div_le_div_iff₀ hc1 hc2]
          have hstepR : ((n - k : ℕ) : ℝ) *
              ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = k ∧ Γ.event s)).card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) *
              ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = k + 1 ∧ Γ.event s)).card : ℝ) := by
            exact_mod_cast hstep
          have hchooseR : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
              ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
            exact_mod_cast hchoose
          have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
            have : 0 < n - k := by omega
            exact_mod_cast this
          nlinarith

/-- Decomposition of `probBernoulli` by cardinality `i ∈ {0, ..., n}`. -/
lemma probBernoulli_eq_sum_card {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    probBernoulli p E =
      ∑ i ∈ Finset.range (n + 1), probBernoulli p (fun s => E s ∧ eventExact i s) := by
  unfold probBernoulli eventExact
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun i => @Finset.filter _ (fun s : Finset (Fin n) => E s ∧ s.card = i)
        (Classical.decPred _) Finset.univ) := by
    intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hij (h1.2.symm.trans h2.2)
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
  constructor
  · intro hE
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), hE, rfl⟩
  · rintro ⟨_, _, hE, _⟩
    exact hE

lemma probBernoulli_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset (Fin n) → Prop) :
    0 ≤ probBernoulli p E := by
  unfold probBernoulli
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma probBernoulli_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Finset (Fin n) → Prop} (h : ∀ s, E₁ s → E₂ s) :
    probBernoulli p E₁ ≤ probBernoulli p E₂ := by
  unfold probBernoulli
  have hsub : @Finset.filter _ E₁ (Classical.decPred E₁) Finset.univ ⊆
      @Finset.filter _ E₂ (Classical.decPred E₂) Finset.univ := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact h s hs
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro s _ _
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma probBernoulli_univ {n : ℕ} (p : ℝ) :
    probBernoulli p (fun _ : Finset (Fin n) => True) = 1 := by
  rw [probBernoulli_eq_sum_card]
  have h1 : ∀ i ∈ Finset.range (n + 1),
      probBernoulli p (fun s : Finset (Fin n) => True ∧ eventExact i s) =
      p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
    intro i _
    have heq : (fun s : Finset (Fin n) => True ∧ eventExact i s) = eventExact (n := n) i := by
      ext s; simp
    rw [heq, probBernoulli_eventExact]
    ring
  rw [Finset.sum_congr rfl h1]
  have hbin := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at hbin
  exact hbin.symm

lemma probBernoulli_compl {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    probBernoulli p (fun s => ¬ E s) = 1 - probBernoulli p E := by
  have h := probBernoulli_univ (n := n) p
  unfold probBernoulli at h ⊢
  let s1 := @Finset.filter _ E (Classical.decPred E) Finset.univ
  let s2 := @Finset.filter _ (fun s => ¬ E s) (Classical.decPred _) Finset.univ
  have hsplit : (Finset.univ : Finset (Finset (Fin n))) = s1 ∪ s2 := by
    ext s
    simp only [s1, s2, mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact em (E s)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [s1, s2, mem_filter, mem_univ, true_and] at h1 h2
    exact h2 h1
  have htr : @Finset.filter _ (fun _ : Finset (Fin n) => True) (Classical.decPred _) Finset.univ =
      Finset.univ := by ext s; simp
  rw [htr, hsplit, Finset.sum_union hdisj] at h
  change ∑ s ∈ s2, p ^ s.card * (1 - p) ^ (n - s.card) =
      1 - ∑ s ∈ s1, p ^ s.card * (1 - p) ^ (n - s.card)
  linarith

lemma probBernoulli_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset (Fin n) → Prop) :
    probBernoulli p E ≤ 1 := by
  rw [← probBernoulli_univ (n := n) p]
  exact probBernoulli_mono hp0 hp1 (fun _ _ => trivial)

/-- **Equation (2.6)**: `P_p[Γ | A_m] ≤ P_p[Γ | Ā_m]`. -/
theorem cond_bernoulli_le_atLeast {n m : ℕ} (hm : m ≤ n) (Γ : IncreasingEvent n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    probBernoulli p (fun s => Γ.event s ∧ eventExact m s) / probBernoulli p (eventExact (n := n) m) ≤
    probBernoulli p (fun s => Γ.event s ∧ eventAtLeast m s) / probBernoulli p (eventAtLeast (n := n) m) := by
  have hAm_pos : 0 < probBernoulli p (eventExact (n := n) m) := by
    rw [probBernoulli_eventExact]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hm)
      (mul_pos (pow_pos hp0 m) (pow_pos (by linarith) (n - m)))
  have hAbar_pos : 0 < probBernoulli p (eventAtLeast (n := n) m) := by
    refine lt_of_lt_of_le hAm_pos ?_
    exact probBernoulli_mono hp0.le hp1.le (fun s hs => le_of_eq hs.symm)
  rw [div_le_div_iff₀ hAm_pos hAbar_pos]
  let r := ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ Γ.event s)).card : ℝ) /
    (n.choose m : ℝ)
  have hEq : probBernoulli p (fun s => Γ.event s ∧ eventExact m s) =
      r * probBernoulli p (eventExact (n := n) m) := by
    rw [probBernoulli_exact_eq, probBernoulli_eventExact]
    have hch : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    dsimp [r]
    field_simp
  rw [hEq, mul_assoc,
      mul_comm (probBernoulli p (eventExact (n := n) m)) (probBernoulli p (eventAtLeast (n := n) m)),
      ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hAm_pos.le
  rw [probBernoulli_eq_sum_card p (eventAtLeast (n := n) m),
      probBernoulli_eq_sum_card p (fun s => Γ.event s ∧ eventAtLeast m s),
      Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp hi
  by_cases him : m ≤ i
  · have h1 : (fun s : Finset (Fin n) => eventAtLeast m s ∧ eventExact i s) = eventExact i := by
      ext s; simp [eventAtLeast, eventExact]; intro h; omega
    have h2 : (fun s : Finset (Fin n) => (Γ.event s ∧ eventAtLeast m s) ∧ eventExact i s) =
        (fun s => Γ.event s ∧ eventExact i s) := by
      ext s; simp [eventAtLeast, eventExact]; intro _ h; omega
    rw [h1, h2, probBernoulli_exact_eq, probBernoulli_eventExact]
    have hmono := ratio_increasing_mono Γ him hin
    have hch : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hin
    have hw : 0 ≤ p ^ i * (1 - p) ^ (n - i) :=
      mul_nonneg (pow_nonneg hp0.le i) (pow_nonneg (by linarith) (n - i))
    have hr : r * (n.choose i : ℝ) ≤
        ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = i ∧ Γ.event s)).card : ℝ) :=
      (le_div_iff₀ hch).mp hmono
    calc r * ((n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)))
        = (r * (n.choose i : ℝ)) * (p ^ i * (1 - p) ^ (n - i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr hw
  · have h1 : probBernoulli p (fun s : Finset (Fin n) => eventAtLeast m s ∧ eventExact i s) = 0 := by
      unfold probBernoulli eventAtLeast eventExact
      apply Finset.sum_eq_zero
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      omega
    have h2 : probBernoulli p (fun s : Finset (Fin n) => (Γ.event s ∧ eventAtLeast m s) ∧ eventExact i s) = 0 := by
      unfold probBernoulli eventAtLeast eventExact
      apply Finset.sum_eq_zero
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      omega
    rw [h1, h2, mul_zero]

/-- **Equation (3.5)**: `P_p[Γ | Ã_m] ≤ P_p[Γ | A_m]`. -/
theorem cond_bernoulli_atMost_le {n m : ℕ} (hm : m ≤ n) (Γ : IncreasingEvent n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    probBernoulli p (fun s => Γ.event s ∧ eventAtMost m s) / probBernoulli p (eventAtMost (n := n) m) ≤
    probBernoulli p (fun s => Γ.event s ∧ eventExact m s) / probBernoulli p (eventExact (n := n) m) := by
  have hAm_pos : 0 < probBernoulli p (eventExact (n := n) m) := by
    rw [probBernoulli_eventExact]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hm)
      (mul_pos (pow_pos hp0 m) (pow_pos (by linarith) (n - m)))
  have hAtilde_pos : 0 < probBernoulli p (eventAtMost (n := n) m) := by
    refine lt_of_lt_of_le hAm_pos ?_
    exact probBernoulli_mono hp0.le hp1.le (fun s hs => le_of_eq hs)
  rw [div_le_div_iff₀ hAtilde_pos hAm_pos]
  let r := ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = m ∧ Γ.event s)).card : ℝ) /
    (n.choose m : ℝ)
  have hEq : probBernoulli p (fun s => Γ.event s ∧ eventExact m s) =
      r * probBernoulli p (eventExact (n := n) m) := by
    rw [probBernoulli_exact_eq, probBernoulli_eventExact]
    have hch : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    dsimp [r]
    field_simp
  rw [hEq]
  have hrhs : r * probBernoulli p (eventExact (n := n) m) * probBernoulli p (eventAtMost (n := n) m) =
      (r * probBernoulli p (eventAtMost (n := n) m)) * probBernoulli p (eventExact (n := n) m) := by ring
  rw [hrhs]
  apply mul_le_mul_of_nonneg_right _ hAm_pos.le
  rw [probBernoulli_eq_sum_card p (eventAtMost (n := n) m),
      probBernoulli_eq_sum_card p (fun s => Γ.event s ∧ eventAtMost m s),
      Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases him : i ≤ m
  · have h1 : (fun s : Finset (Fin n) => eventAtMost m s ∧ eventExact i s) = eventExact i := by
      ext s; simp [eventAtMost, eventExact]; intro h; omega
    have h2 : (fun s : Finset (Fin n) => (Γ.event s ∧ eventAtMost m s) ∧ eventExact i s) =
        (fun s => Γ.event s ∧ eventExact i s) := by
      ext s; simp [eventAtMost, eventExact]; intro _ h; omega
    rw [h1, h2, probBernoulli_exact_eq, probBernoulli_eventExact]
    have hmono := ratio_increasing_mono Γ him hm
    have hch : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (him.trans hm)
    have hw : 0 ≤ p ^ i * (1 - p) ^ (n - i) :=
      mul_nonneg (pow_nonneg hp0.le i) (pow_nonneg (by linarith) (n - i))
    have hr : ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = i ∧ Γ.event s)).card : ℝ) ≤
        r * (n.choose i : ℝ) :=
      (div_le_iff₀ hch).mp hmono
    calc ((Finset.univ.filter (fun s : Finset (Fin n) => s.card = i ∧ Γ.event s)).card : ℝ) *
          (p ^ i * (1 - p) ^ (n - i))
        ≤ (r * (n.choose i : ℝ)) * (p ^ i * (1 - p) ^ (n - i)) :=
          mul_le_mul_of_nonneg_right hr hw
      _ = r * ((n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i))) := by ring
  · have h1 : probBernoulli p (fun s : Finset (Fin n) => eventAtMost m s ∧ eventExact i s) = 0 := by
      unfold probBernoulli eventAtMost eventExact
      apply Finset.sum_eq_zero
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      omega
    have h2 : probBernoulli p (fun s : Finset (Fin n) => (Γ.event s ∧ eventAtMost m s) ∧ eventExact i s) = 0 := by
      unfold probBernoulli eventAtMost eventExact
      apply Finset.sum_eq_zero
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      omega
    rw [h1, h2, mul_zero]

/-! ### Equations (2.9) & (3.7): Exponential Hoeffding bounds for Bernoulli sums -/

/-- Hoeffding's MGF lemma for a Bernoulli(`p`) random variable:
`1 - p + p * exp t ≤ exp (p * t + t^2 / 8)`. -/
lemma hoeffding_bernoulli_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    1 - p + p * Real.exp t ≤ Real.exp (p * t + t ^ 2 / 8) := by
  have hpos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := by
    intro x
    rcases eq_or_lt_of_le hp0 with rfl | hp0'
    · simp
    · nlinarith [Real.exp_pos x]
  suffices hlog : Real.log (1 - p + p * Real.exp t) ≤ p * t + t ^ 2 / 8 by
    calc 1 - p + p * Real.exp t = Real.exp (Real.log (1 - p + p * Real.exp t)) :=
          (Real.exp_log (hpos t)).symm
      _ ≤ Real.exp (p * t + t ^ 2 / 8) := Real.exp_le_exp.mpr hlog
  let f : ℝ → ℝ := fun x => Real.log (1 - p + p * Real.exp x) - p * x - x ^ 2 / 8
  let f' : ℝ → ℝ := fun x => p * Real.exp x / (1 - p + p * Real.exp x) - p - x / 4
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun y => 1 - p + p * Real.exp y) (p * Real.exp x) x := by
      have := (Real.hasDerivAt_exp x).const_mul p
      simpa using this.const_add (1 - p)
    have h2 : HasDerivAt (fun y => Real.log (1 - p + p * Real.exp y))
        (p * Real.exp x / (1 - p + p * Real.exp x)) x :=
      h1.log (hpos x).ne'
    have h3 : HasDerivAt (fun y => p * y) p x := by simpa using (hasDerivAt_id x).const_mul p
    have h4 : HasDerivAt (fun y => y ^ 2 / 8) (x / 4) x := by
      have := ((hasDerivAt_pow 2 x).div_const 8)
      convert this using 1; ring
    exact (h2.sub h3).sub h4
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f'
      (p * Real.exp x * (1 - p) / (1 - p + p * Real.exp x) ^ 2 - 1 / 4) x := by
    intro x
    have hnum : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun y => 1 - p + p * Real.exp y) (p * Real.exp x) x := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden (hpos x).ne'
    have hq' : HasDerivAt (fun y => p * Real.exp y / (1 - p + p * Real.exp y))
        (p * Real.exp x * (1 - p) / (1 - p + p * Real.exp x) ^ 2) x := by
      convert hq using 1; ring
    have hlin : HasDerivAt (fun y => y / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact (hq'.sub_const p).sub hlin
  have hf'_anti : Antitone f' := by
    apply antitone_of_deriv_nonpos
    · exact fun x => (hf'_deriv x).differentiableAt
    · intro x
      rw [(hf'_deriv x).deriv]
      have hd := hpos x
      have hsq : 0 ≤ (1 - p - p * Real.exp x) ^ 2 := sq_nonneg _
      have hle : p * Real.exp x * (1 - p) ≤ (1 - p + p * Real.exp x) ^ 2 / 4 := by linarith
      rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos hd)]
      linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : f' 0 = 0 := by simp [f']
  have hft : f t ≤ 0 := by
    rcases le_or_gt 0 t with ht | ht
    · have hanti : AntitoneOn f (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr (fun x => (hf_deriv x).differentiableAt.continuousAt)).continuousOn
        · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(hf_deriv x).deriv]
          exact (hf'_anti hx.le).trans hf'0.le
      rw [← hf0]
      exact hanti (by simp) ht ht
    · have hmono : MonotoneOn f (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact (continuous_iff_continuousAt.mpr (fun x => (hf_deriv x).differentiableAt.continuousAt)).continuousOn
        · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Iic] at hx
          rw [(hf_deriv x).deriv]
          exact hf'0.ge.trans (hf'_anti hx.le)
      rw [← hf0]
      exact hmono ht.le (by simp) ht.le
  dsimp [f] at hft
  linarith

/-- MGF identity for `probBernoulli`:
`∑ s, p^|s| (1-p)^(n-|s|) exp(t * |s|) = (1 - p + p * exp t)^n`. -/
lemma sum_bernoulli_exp {n : ℕ} (p t : ℝ) :
    ∑ s : Finset (Fin n), p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (s.card : ℝ)) =
    (1 - p + p * Real.exp t) ^ n := by
  have hbin := add_pow (p * Real.exp t) (1 - p) n
  rw [add_comm (p * Real.exp t) (1 - p)] at hbin
  rw [hbin]
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion
        (fun i => Finset.univ.filter (fun s : Finset (Fin n) => s.card = i)) := by
    ext s
    simp only [mem_univ, mem_biUnion, mem_range, mem_filter, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun i => Finset.univ.filter (fun s : Finset (Fin n) => s.card = i)) := by
    intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro i _
  have hcongr : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = i),
      p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (s.card : ℝ)) =
      ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = i),
      (p ^ i * (1 - p) ^ (n - i) * Real.exp (t * (i : ℝ))) := by
    apply Finset.sum_congr rfl
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [hs]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_eventExact, mul_pow, ← Real.exp_nat_mul]
  have hmul : (i : ℝ) * t = t * (i : ℝ) := mul_comm _ _
  rw [hmul]
  ring

/-- **Hoeffding lower tail bound (Eq. 2.9)**:
If `m ≤ n * (p - δ)` with `δ ≥ 0`, then `P_p[|s| < m] ≤ exp(-2 n δ^2)`. -/
theorem probBernoulli_lt_le_exp {n m : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hm : (m : ℝ) ≤ (n : ℝ) * (p - δ)) :
    probBernoulli p (fun s : Finset (Fin n) => s.card < m) ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  let t : ℝ := -4 * δ
  have ht_nonpos : t ≤ 0 := by dsimp [t]; linarith
  have hmarkov : probBernoulli p (fun s : Finset (Fin n) => s.card < m) *
      Real.exp (t * (m : ℝ)) ≤ (1 - p + p * Real.exp t) ^ n := by
    rw [← sum_bernoulli_exp p t]
    unfold probBernoulli
    rw [Finset.sum_mul]
    let S := @Finset.filter _ (fun s : Finset (Fin n) => s.card < m)
      (Classical.decPred _) Finset.univ
    calc ∑ s ∈ S, p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (m : ℝ))
        ≤ ∑ s ∈ S, p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (s.card : ℝ)) := by
          apply Finset.sum_le_sum
          intro s hs
          simp only [S, mem_filter, mem_univ, true_and] at hs
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
          apply Real.exp_le_exp.mpr
          have hsm : (s.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs.le
          nlinarith
      _ ≤ ∑ s : Finset (Fin n),
          p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (s.card : ℝ)) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro s
          exact mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
            (Real.exp_pos _).le
  have hmgf : (1 - p + p * Real.exp t) ^ n ≤ Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8)) := by
    have h1 := hoeffding_bernoulli_mgf hp0 hp1 t
    have hnonneg : 0 ≤ 1 - p + p * Real.exp t := by nlinarith [Real.exp_pos t]
    calc (1 - p + p * Real.exp t) ^ n
        ≤ (Real.exp (p * t + t ^ 2 / 8)) ^ n := pow_le_pow_left₀ hnonneg h1 n
      _ = Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8)) := by rw [← Real.exp_nat_mul]
  have hcomb : probBernoulli p (fun s : Finset (Fin n) => s.card < m) ≤
      Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8) - t * (m : ℝ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans hmgf
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  dsimp [t]
  nlinarith

/-- **Equation (2.9)**: `P_p[Ā_m] ≥ 1 - exp(-2 n δ^2)`. -/
theorem probBernoulli_atLeast_ge {n m : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hm : (m : ℝ) ≤ (n : ℝ) * (p - δ)) :
    1 - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤ probBernoulli p (eventAtLeast (n := n) m) := by
  have heq : (eventAtLeast (n := n) m) = (fun s : Finset (Fin n) => ¬ (s.card < m)) := by
    ext s; simp [eventAtLeast]
  rw [heq, probBernoulli_compl]
  linarith [probBernoulli_lt_le_exp hp0 hp1 hδ hm]

/-- **Hoeffding upper tail bound (Eq. 3.7)**:
If `n * (p + δ) ≤ m` with `δ ≥ 0`, then `P_p[|s| > m] ≤ exp(-2 n δ^2)`. -/
theorem probBernoulli_gt_le_exp {n m : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hm : (n : ℝ) * (p + δ) ≤ (m : ℝ)) :
    probBernoulli p (fun s : Finset (Fin n) => m < s.card) ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  let t : ℝ := 4 * δ
  have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith
  have hmarkov : probBernoulli p (fun s : Finset (Fin n) => m < s.card) *
      Real.exp (t * (m : ℝ)) ≤ (1 - p + p * Real.exp t) ^ n := by
    rw [← sum_bernoulli_exp p t]
    unfold probBernoulli
    rw [Finset.sum_mul]
    let S := @Finset.filter _ (fun s : Finset (Fin n) => m < s.card)
      (Classical.decPred _) Finset.univ
    calc ∑ s ∈ S, p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (m : ℝ))
        ≤ ∑ s ∈ S, p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (s.card : ℝ)) := by
          apply Finset.sum_le_sum
          intro s hs
          simp only [S, mem_filter, mem_univ, true_and] at hs
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
          apply Real.exp_le_exp.mpr
          have hsm : (m : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs.le
          nlinarith
      _ ≤ ∑ s : Finset (Fin n),
          p ^ s.card * (1 - p) ^ (n - s.card) * Real.exp (t * (s.card : ℝ)) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro s
          exact mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
            (Real.exp_pos _).le
  have hmgf : (1 - p + p * Real.exp t) ^ n ≤ Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8)) := by
    have h1 := hoeffding_bernoulli_mgf hp0 hp1 t
    have hnonneg : 0 ≤ 1 - p + p * Real.exp t := by nlinarith [Real.exp_pos t]
    calc (1 - p + p * Real.exp t) ^ n
        ≤ (Real.exp (p * t + t ^ 2 / 8)) ^ n := pow_le_pow_left₀ hnonneg h1 n
      _ = Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8)) := by rw [← Real.exp_nat_mul]
  have hcomb : probBernoulli p (fun s : Finset (Fin n) => m < s.card) ≤
      Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8) - t * (m : ℝ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans hmgf
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  dsimp [t]
  nlinarith

/-- **Equation (3.7)**: `P_p[Ã_m] ≥ 1 - exp(-2 n δ^2)`. -/
theorem probBernoulli_atMost_ge {n m : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hm : (n : ℝ) * (p + δ) ≤ (m : ℝ)) :
    1 - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤ probBernoulli p (eventAtMost (n := n) m) := by
  have heq : (eventAtMost (n := n) m) = (fun s : Finset (Fin n) => ¬ (m < s.card)) := by
    ext s; simp [eventAtMost]
  rw [heq, probBernoulli_compl]
  linarith [probBernoulli_gt_le_exp hp0 hp1 hδ hm]

/-! ### Master Tail Bounds (Equations 2.10, 3.8, and 3.14) -/

/-- Helper: `P_p[E ∧ F] + P_p[¬E ∧ F] = P_p[F]`. -/
lemma probBernoulli_and_add_not_and {n : ℕ} (p : ℝ) (E F : Finset (Fin n) → Prop) :
    probBernoulli p (fun s => E s ∧ F s) + probBernoulli p (fun s => ¬ E s ∧ F s) =
      probBernoulli p F := by
  unfold probBernoulli
  let s1 := @Finset.filter _ (fun s => E s ∧ F s) (Classical.decPred _) Finset.univ
  let s2 := @Finset.filter _ (fun s => ¬ E s ∧ F s) (Classical.decPred _) Finset.univ
  let sF := @Finset.filter _ F (Classical.decPred _) Finset.univ
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [s1, s2, mem_filter, mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  have hunion : s1 ∪ s2 = sF := by
    ext s
    simp only [s1, s2, sF, mem_union, mem_filter, mem_univ, true_and]
    tauto
  change (∑ s ∈ s1, _) + (∑ s ∈ s2, _) = ∑ s ∈ sF, _
  rw [← Finset.sum_union hdisj, hunion]

/-- **Equation (2.10)** (lower tail upper bound):
`P[p_c^{(L)} ≤ m/n] ≤ π_L(p) / (1 - exp(-2 n δ^2))`. -/
theorem tail_lower_upper_bound {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Γ : IncreasingEvent n)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    (hmn : (m : ℝ) ≤ (n : ℝ) * (p - δ))
    (hexp : Real.exp (-2 * (n : ℝ) * δ ^ 2) < 1) :
    probUnif (fun ω => pcL Γ ω ≤ (m : ℝ) / (n : ℝ)) ≤
      crossingProb Γ p / (1 - Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
  rw [probUnif_pcL_le_eq_cond_bernoulli hn hm Γ hp0 hp1]
  refine (cond_bernoulli_le_atLeast hm Γ hp0 hp1).trans ?_
  have hden_ge := probBernoulli_atLeast_ge (n := n) (m := m) hp0.le hp1.le hδ.le hmn
  have hden_pos : 0 < 1 - Real.exp (-2 * (n : ℝ) * δ ^ 2) := by linarith
  have hnum_le : probBernoulli p (fun s => Γ.event s ∧ eventAtLeast m s) ≤ crossingProb Γ p :=
    probBernoulli_mono hp0.le hp1.le (fun _ h => h.1)
  exact div_le_div₀ (probBernoulli_nonneg hp0.le hp1.le _) hnum_le hden_pos hden_ge

/-- **Upper-tail analog of Equation (2.10)**:
`P[p_c^{(L)} > m/n] ≤ (1 - π_L(p)) / (1 - exp(-2 n δ^2))`. -/
theorem tail_upper_upper_bound {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Γ : IncreasingEvent n)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    (hmn : (n : ℝ) * (p + δ) ≤ (m : ℝ))
    (hexp : Real.exp (-2 * (n : ℝ) * δ ^ 2) < 1) :
    probUnif (fun ω => (m : ℝ) / (n : ℝ) < pcL Γ ω) ≤
      (1 - crossingProb Γ p) / (1 - Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
  have hcomp : probUnif (fun ω => (m : ℝ) / (n : ℝ) < pcL Γ ω) =
      1 - probUnif (fun ω => pcL Γ ω ≤ (m : ℝ) / (n : ℝ)) := by
    have heq : (fun ω => (m : ℝ) / (n : ℝ) < pcL Γ ω) =
        (fun ω => ¬ (pcL Γ ω ≤ (m : ℝ) / (n : ℝ))) := by ext ω; simp
    rw [heq, probUnif_compl]
  rw [hcomp, probUnif_pcL_le_eq_cond_bernoulli hn hm Γ hp0 hp1]
  have h1 := cond_bernoulli_atMost_le hm Γ hp0 hp1
  have hAtilde_ge := probBernoulli_atMost_ge (n := n) (m := m) hp0.le hp1.le hδ.le hmn
  have hden_pos : 0 < 1 - Real.exp (-2 * (n : ℝ) * δ ^ 2) := by linarith
  have hAtilde_pos : 0 < probBernoulli p (eventAtMost (n := n) m) :=
    lt_of_lt_of_le hden_pos hAtilde_ge
  have hsplit := probBernoulli_and_add_not_and p Γ.event (eventAtMost (n := n) m)
  have hcompl_eq : 1 - probBernoulli p (fun s => Γ.event s ∧ eventAtMost m s) /
      probBernoulli p (eventAtMost (n := n) m) =
      probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtMost m s) /
      probBernoulli p (eventAtMost (n := n) m) := by
    field_simp [hAtilde_pos.ne']
    linarith
  have hnum_le : probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtMost m s) ≤
      1 - crossingProb Γ p := by
    unfold crossingProb
    rw [← probBernoulli_compl p Γ.event]
    exact probBernoulli_mono hp0.le hp1.le (fun _ h => h.1)
  calc 1 - probBernoulli p (fun s => Γ.event s ∧ eventExact m s) / probBernoulli p (eventExact (n := n) m)
      ≤ 1 - probBernoulli p (fun s => Γ.event s ∧ eventAtMost m s) / probBernoulli p (eventAtMost (n := n) m) := by
        linarith
    _ = probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtMost m s) / probBernoulli p (eventAtMost (n := n) m) :=
        hcompl_eq
    _ ≤ (1 - crossingProb Γ p) / (1 - Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
        div_le_div₀ (by unfold crossingProb; rw [← probBernoulli_compl]; exact probBernoulli_nonneg hp0.le hp1.le _)
          hnum_le hden_pos hAtilde_ge

/-- **Equation (3.8)** (lower bound on the lower tail):
`P[p_c^{(L)} ≤ m/n] ≥ π_L(p) - exp(-2 n δ^2)`. -/
theorem tail_lower_lower_bound {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Γ : IncreasingEvent n)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    (hmn : (n : ℝ) * (p + δ) ≤ (m : ℝ)) :
    crossingProb Γ p - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤
      probUnif (fun ω => pcL Γ ω ≤ (m : ℝ) / (n : ℝ)) := by
  rw [probUnif_pcL_le_eq_cond_bernoulli hn hm Γ hp0 hp1]
  refine le_trans ?_ (cond_bernoulli_atMost_le hm Γ hp0 hp1)
  have hsplit := probBernoulli_and_add_not_and p (eventAtMost (n := n) m) Γ.event
  have hcomm1 : probBernoulli p (fun s => eventAtMost m s ∧ Γ.event s) =
      probBernoulli p (fun s => Γ.event s ∧ eventAtMost m s) := by
    congr 1; ext s; exact and_comm
  have hle : probBernoulli p (fun s : Finset (Fin n) => ¬ eventAtMost m s ∧ Γ.event s) ≤
      probBernoulli p (fun s : Finset (Fin n) => ¬ eventAtMost m s) :=
    probBernoulli_mono hp0.le hp1.le (fun _ h => h.1)
  have hexp_bound : probBernoulli p (fun s : Finset (Fin n) => ¬ eventAtMost m s) ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    have heq : (fun s : Finset (Fin n) => ¬ eventAtMost m s) = (fun s => m < s.card) := by
      ext s; simp [eventAtMost]
    rw [heq]
    exact probBernoulli_gt_le_exp hp0.le hp1.le hδ.le hmn
  have hAtilde_le : probBernoulli p (eventAtMost (n := n) m) ≤ 1 :=
    probBernoulli_le_one hp0.le hp1.le _
  have hAtilde_pos : 0 < probBernoulli p (eventAtMost (n := n) m) := by
    refine lt_of_lt_of_le ?_ (probBernoulli_mono hp0.le hp1.le (fun s (hs : eventExact m s) => le_of_eq hs))
    rw [probBernoulli_eventExact]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hm)
      (mul_pos (pow_pos hp0 m) (pow_pos (by linarith) (n - m)))
  have hnum_ge : crossingProb Γ p - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤
      probBernoulli p (fun s => Γ.event s ∧ eventAtMost m s) := by
    unfold crossingProb; linarith
  by_cases hsign : 0 ≤ crossingProb Γ p - Real.exp (-2 * (n : ℝ) * δ ^ 2)
  · calc crossingProb Γ p - Real.exp (-2 * (n : ℝ) * δ ^ 2)
        = (crossingProb Γ p - Real.exp (-2 * (n : ℝ) * δ ^ 2)) / 1 := (div_one _).symm
      _ ≤ probBernoulli p (fun s => Γ.event s ∧ eventAtMost m s) /
          probBernoulli p (eventAtMost (n := n) m) :=
          div_le_div₀ (probBernoulli_nonneg hp0.le hp1.le _) hnum_ge hAtilde_pos hAtilde_le
  · have hsign' : crossingProb Γ p - Real.exp (-2 * (n : ℝ) * δ ^ 2) < 0 := lt_of_not_ge hsign
    exact hsign'.le.trans (div_nonneg (probBernoulli_nonneg hp0.le hp1.le _) hAtilde_pos.le)

/-- **Equation (3.14)** (lower bound on the upper tail):
`P[p_c^{(L)} > m/n] ≥ (1 - π_L(p)) - exp(-2 n δ^2)`. -/
theorem tail_upper_lower_bound {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Γ : IncreasingEvent n)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    (hmn : (m : ℝ) ≤ (n : ℝ) * (p - δ)) :
    (1 - crossingProb Γ p) - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤
      probUnif (fun ω => (m : ℝ) / (n : ℝ) < pcL Γ ω) := by
  have hcomp : probUnif (fun ω => (m : ℝ) / (n : ℝ) < pcL Γ ω) =
      1 - probUnif (fun ω => pcL Γ ω ≤ (m : ℝ) / (n : ℝ)) := by
    have heq : (fun ω => (m : ℝ) / (n : ℝ) < pcL Γ ω) =
        (fun ω => ¬ (pcL Γ ω ≤ (m : ℝ) / (n : ℝ))) := by ext ω; simp
    rw [heq, probUnif_compl]
  rw [hcomp, probUnif_pcL_le_eq_cond_bernoulli hn hm Γ hp0 hp1]
  have h1 := cond_bernoulli_le_atLeast hm Γ hp0 hp1
  have hAbar_pos : 0 < probBernoulli p (eventAtLeast (n := n) m) := by
    refine lt_of_lt_of_le ?_ (probBernoulli_mono hp0.le hp1.le (fun s (hs : eventExact m s) => le_of_eq hs.symm))
    rw [probBernoulli_eventExact]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hm)
      (mul_pos (pow_pos hp0 m) (pow_pos (by linarith) (n - m)))
  have hAbar_le : probBernoulli p (eventAtLeast (n := n) m) ≤ 1 :=
    probBernoulli_le_one hp0.le hp1.le _
  have hsplit := probBernoulli_and_add_not_and p Γ.event (eventAtLeast (n := n) m)
  have hcompl_eq : 1 - probBernoulli p (fun s => Γ.event s ∧ eventAtLeast m s) /
      probBernoulli p (eventAtLeast (n := n) m) =
      probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtLeast m s) /
      probBernoulli p (eventAtLeast (n := n) m) := by
    field_simp [hAbar_pos.ne']
    linarith
  have hsplit2 := probBernoulli_and_add_not_and p (eventAtLeast (n := n) m) (fun s => ¬ Γ.event s)
  have hcomm2 : probBernoulli p (fun s => eventAtLeast m s ∧ ¬ Γ.event s) =
      probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtLeast m s) := by
    congr 1; ext s; exact and_comm
  have hle : probBernoulli p (fun s : Finset (Fin n) => ¬ eventAtLeast m s ∧ ¬ Γ.event s) ≤
      probBernoulli p (fun s : Finset (Fin n) => ¬ eventAtLeast m s) :=
    probBernoulli_mono hp0.le hp1.le (fun _ h => h.1)
  have hexp_bound : probBernoulli p (fun s : Finset (Fin n) => ¬ eventAtLeast m s) ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    have heq : (fun s : Finset (Fin n) => ¬ eventAtLeast m s) = (fun s => s.card < m) := by
      ext s; simp [eventAtLeast]
    rw [heq]
    exact probBernoulli_lt_le_exp hp0.le hp1.le hδ.le hmn
  have hnum_ge : (1 - crossingProb Γ p) - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤
      probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtLeast m s) := by
    unfold crossingProb
    rw [← probBernoulli_compl p Γ.event]
    linarith
  have hge : probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtLeast m s) /
      probBernoulli p (eventAtLeast (n := n) m) ≤
      1 - probBernoulli p (fun s => Γ.event s ∧ eventExact m s) / probBernoulli p (eventExact (n := n) m) := by
    linarith [h1, hcompl_eq]
  refine le_trans ?_ hge
  by_cases hsign : 0 ≤ (1 - crossingProb Γ p) - Real.exp (-2 * (n : ℝ) * δ ^ 2)
  · calc (1 - crossingProb Γ p) - Real.exp (-2 * (n : ℝ) * δ ^ 2)
        = ((1 - crossingProb Γ p) - Real.exp (-2 * (n : ℝ) * δ ^ 2)) / 1 := (div_one _).symm
      _ ≤ probBernoulli p (fun s => ¬ Γ.event s ∧ eventAtLeast m s) /
          probBernoulli p (eventAtLeast (n := n) m) :=
          div_le_div₀ (probBernoulli_nonneg hp0.le hp1.le _) hnum_ge hAbar_pos hAbar_le
  · have hsign' : (1 - crossingProb Γ p) - Real.exp (-2 * (n : ℝ) * δ ^ 2) < 0 := lt_of_not_ge hsign
    exact hsign'.le.trans (div_nonneg (probBernoulli_nonneg hp0.le hp1.le _) hAbar_pos.le)

end PercolationThreshold
