module

public import SquareSite.Lower.HistoryModel
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Proofs for the abstract history coupling. -/

public section

namespace SquareSite.History

open Finset

variable {V : Type*} [DecidableEq V]

theorem prodMass_split (q : ℝ) {B R : Finset V} (hB : B ⊆ R) (Z : Finset V) :
    prodMass q R Z = prodMass q B (Z ∩ B) * prodMass q (R \ B) (Z \ B) := by
  unfold prodMass
  conv_lhs => rw [← union_sdiff_of_subset hB]
  rw [prod_union disjoint_sdiff]
  congr 1
  · apply prod_congr rfl; intro v hv; simp [hv]
  · apply prod_congr rfl; intro v hv
    have : v ∉ B := (mem_sdiff.mp hv).2
    simp [this]

private theorem inter_union_sdiff' (Z B : Finset V) : Z ∩ B ∪ Z \ B = Z := by
  rw [union_comm]; exact sdiff_union_inter Z B

/-- Fubini for independent masks on a batch and its complement. -/
theorem sum_prodMass_split (q : ℝ) {B R : Finset V} (hB : B ⊆ R) (g : Finset V → ℝ) :
    ∑ Z ∈ R.powerset, prodMass q R Z * g Z =
      ∑ ξ ∈ B.powerset, prodMass q B ξ *
        ∑ Z ∈ (R \ B).powerset, prodMass q (R \ B) Z * g (ξ ∪ Z) := by
  simp_rw [mul_sum, ← sum_product']
  refine sum_nbij' (fun Z ↦ (Z ∩ B, Z \ B)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [mem_product, mem_powerset] at hZ ⊢
    exact ⟨inter_subset_right, sdiff_subset_sdiff hZ le_rfl⟩
  · rintro ⟨ξ, Z⟩ h
    simp only [mem_product, mem_powerset] at h ⊢
    exact union_subset (h.1.trans hB) (h.2.trans sdiff_subset)
  · intro Z _
    simp
  · rintro ⟨ξ, Z⟩ h
    simp only [mem_product, mem_powerset] at h
    have hZ : ∀ v ∈ Z, v ∉ B := fun v hv ↦ (mem_sdiff.mp (h.2 hv)).2
    have hξ := h.1
    refine Prod.ext ?_ ?_
    · ext v
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h2 (hZ v h1)
      · intro h1; exact ⟨Or.inl h1, hξ h1⟩
    · ext v
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (hξ h1) h2
        · exact h1
      · intro h1; exact ⟨Or.inr h1, hZ v h1⟩
  · intro Z hZ
    simp only [mem_powerset] at hZ
    rw [prodMass_split q hB Z, inter_union_sdiff', mul_assoc]

theorem prodMass_eq (q : ℝ) {R Z : Finset V} (hZ : Z ⊆ R) :
    prodMass q R Z = q ^ Z.card * (1 - q) ^ (R \ Z).card := by
  unfold prodMass
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hZ, ← sdiff_eq_filter]
  simp

theorem sum_prodMass (q : ℝ) (R : Finset V) : ∑ Z ∈ R.powerset, prodMass q R Z = 1 := by
  have h := prod_add (fun _ : V ↦ q) (fun _ ↦ 1 - q) R
  simp only [add_sub_cancel, prod_const_one, prod_const] at h
  rw [h]
  refine sum_congr rfl fun Z hZ ↦ ?_
  rw [prodMass_eq q (mem_powerset.mp hZ)]

theorem prodMass_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (R Z : Finset V) :
    0 ≤ prodMass q R Z :=
  prod_nonneg fun v _ ↦ by split_ifs <;> linarith

/-- The comparison field of the history coupling has exactly the independent law. -/
theorem joint_comparison_marginal (q : ℝ) (e : Explore V) {R : Finset V}
    (he : WellFormed q e R) (Y D X : Finset V) (g : Finset V → ℝ) :
    joint q e R Y D X (fun _ _ X' ↦ g X') = ∑ Z ∈ R.powerset, prodMass q R Z * g (X ∪ Z) := by
  induction e generalizing R Y D X with
  | stop => rfl
  | step B w next ih =>
    obtain ⟨hB, hrow, -, -, hnext⟩ := he
    simp only [joint]
    simp_rw [ih _ (hnext _), ← sum_mul]
    rw [sum_prodMass_split q hB]
    refine sum_congr rfl fun ξ hξ ↦ ?_
    rw [hrow ξ hξ]
    simp_rw [union_assoc]

/-- The recorded process of the history coupling has the sequential record law. -/
theorem joint_record_marginal (q : ℝ) (e : Explore V) (R Y D X : Finset V)
    (g : Finset V → Finset V → ℝ) :
    joint q e R Y D X (fun Y' D' _ ↦ g Y' D') = recordExpect e Y D g := by
  induction e generalizing R Y D X with
  | stop =>
    simp only [joint, recordExpect]
    rw [← sum_mul, sum_prodMass, one_mul]
  | step B w next ih =>
    simp only [joint, recordExpect]
    simp_rw [ih]
    rw [sum_comm]
    simp_rw [sum_mul]

/-- Almost surely, every comparison success on a revealed site is a recorded success. -/
theorem joint_support (q : ℝ) (e : Explore V) {R : Finset V} (he : WellFormed q e R)
    {Y D X : Finset V} (hXY : X ⊆ Y) (hDR : Disjoint D R)
    (f : Finset V → Finset V → Finset V → ℝ)
    (hf : ∀ Y' D' X', X' ∩ D' ⊆ Y' → f Y' D' X' = 0) :
    joint q e R Y D X f = 0 := by
  induction e generalizing R Y D X with
  | stop =>
    simp only [joint]
    refine sum_eq_zero fun Z hZ ↦ ?_
    rw [hf, mul_zero]
    intro v hv
    simp only [mem_inter, mem_union] at hv
    rcases hv with ⟨hv | hv, hd⟩
    · exact hXY hv
    · exact absurd (mem_powerset.mp hZ hv) (disjoint_left.mp hDR hd)
  | step B w next ih =>
    obtain ⟨hB, -, hsupp, -, hnext⟩ := he
    simp only [joint]
    refine sum_eq_zero fun ξ _ ↦ sum_eq_zero fun y _ ↦ ?_
    by_cases hw : w ξ y = 0
    · rw [hw, zero_mul]
    · rw [ih _ (hnext y) (union_subset_union hXY (hsupp ξ y hw)), mul_zero]
      rw [disjoint_union_left]
      exact ⟨disjoint_of_subset_right sdiff_subset hDR, disjoint_sdiff⟩

/-- The joint functional is positive. -/
theorem joint_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (e : Explore V) {R : Finset V}
    (he : WellFormed q e R) (Y D X : Finset V) (f : Finset V → Finset V → Finset V → ℝ)
    (hf : ∀ Y' D' X', 0 ≤ f Y' D' X') : 0 ≤ joint q e R Y D X f := by
  induction e generalizing R Y D X with
  | stop => exact sum_nonneg fun Z _ ↦ mul_nonneg (prodMass_nonneg h0 h1 _ _) (hf _ _ _)
  | step B w next ih =>
    obtain ⟨-, -, -, hpos, hnext⟩ := he
    exact sum_nonneg fun ξ _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (hpos ξ y) (ih _ (hnext y) _ _ _)

/-- The finite-horizon history coupling: one positive normalised functional whose
comparison marginal is the independent law on all sites, whose record marginal is the
sequential record law, and under which comparison successes on revealed sites are
recorded successes almost surely. -/
theorem history_coupling {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (e : Explore V) (R : Finset V)
    (he : WellFormed q e R) :
    (∀ g : Finset V → ℝ, joint q e R ∅ ∅ ∅ (fun _ _ X ↦ g X) =
      ∑ Z ∈ R.powerset, prodMass q R Z * g Z) ∧
    (∀ g : Finset V → Finset V → ℝ, joint q e R ∅ ∅ ∅ (fun Y D _ ↦ g Y D) =
      recordExpect e ∅ ∅ g) ∧
    (∀ f : Finset V → Finset V → Finset V → ℝ, (∀ Y D X, X ∩ D ⊆ Y → f Y D X = 0) →
      joint q e R ∅ ∅ ∅ f = 0) ∧
    (∀ f : Finset V → Finset V → Finset V → ℝ, (∀ Y D X, 0 ≤ f Y D X) →
      0 ≤ joint q e R ∅ ∅ ∅ f) ∧
    joint q e R ∅ ∅ ∅ (fun _ _ _ ↦ 1) = 1 := by
  refine ⟨fun g ↦ ?_, fun g ↦ joint_record_marginal q e R ∅ ∅ ∅ g,
    fun f hf ↦ joint_support q e he (empty_subset _) (disjoint_empty_left _) f hf,
    fun f hf ↦ joint_nonneg h0 h1 e he ∅ ∅ ∅ f hf, ?_⟩
  · rw [joint_comparison_marginal q e he]; simp
  · rw [joint_comparison_marginal q e he (g := fun _ ↦ 1)]; simp [sum_prodMass]

end SquareSite.History
