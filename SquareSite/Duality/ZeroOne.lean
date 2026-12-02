module

public import SquareSite.Duality.Probability
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-! # Zero–one law and lattice symmetries for `SquareSite.marks`

Adapts the Bernoulli-shift zero–one law (`ergodic_coordShift_infinitePi`) to the site product
measure `marks : Measure Ranks`, and records `MeasurePreserving` for 90-degree rotations and the
countable-union nullity of tie configurations `∃ z, u z = p`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped symmDiff ENNReal unitInterval

namespace SquareSite.Duality

section Abstract

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Mixing on a generating set-ring implies invariant events have measure `0` or `1`. -/
theorem measure_eq_zero_or_one_of_preimage_eq [IsProbabilityMeasure μ] {C : Set (Set Ω)}
    (hC : IsSetRing C) (hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hgen : mΩ = MeasurableSpace.generateFrom C) {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hmix : ∀ B ∈ C, ∃ n : ℕ, μ (B ∩ T^[n] ⁻¹' B) = μ B * μ B)
    {A : Set Ω} (hA : MeasurableSet A) (hinv : T ⁻¹' A = A) :
    μ A = 0 ∨ μ A = 1 := by
  have key : ∀ ε : ℝ, 0 < ε → |μ.real A - μ.real A * μ.real A| < 4 * ε := by
    intro ε hε
    obtain ⟨B, hBC, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC hcov hgen hA
      (ENNReal.ofReal_pos.2 hε)
    have hBm : MeasurableSet B := by
      have : MeasurableSet[MeasurableSpace.generateFrom C] B :=
        MeasurableSpace.measurableSet_generateFrom hBC
      rwa [← hgen] at this
    obtain ⟨n, hn⟩ := hmix B hBC
    have hS : MeasurePreserving T^[n] μ μ := hT.iterate n
    have hSA : T^[n] ⁻¹' A = A := Function.IsFixedPt.preimage_iterate hinv n
    have hd : μ.real (B ∆ A) < ε := ENNReal.toReal_lt_of_lt_ofReal hBA
    have h1 : |μ.real A - μ.real B| ≤ μ.real (B ∆ A) := by
      rw [symmDiff_comm]
      exact abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hBm.nullMeasurableSet
    have h2 : |μ.real A - μ.real (B ∩ T^[n] ⁻¹' B)| ≤ 2 * μ.real (B ∆ A) := by
      have hpre : μ.real (T^[n] ⁻¹' (A ∆ B)) = μ.real (A ∆ B) := by
        simp only [measureReal_def]
        rw [hS.measure_preimage (hA.symmDiff hBm).nullMeasurableSet]
      calc |μ.real A - μ.real (B ∩ T^[n] ⁻¹' B)|
          = |μ.real (A ∩ T^[n] ⁻¹' A) - μ.real (B ∩ T^[n] ⁻¹' B)| := by
            rw [hSA, Set.inter_self]
        _ ≤ μ.real ((A ∩ T^[n] ⁻¹' A) ∆ (B ∩ T^[n] ⁻¹' B)) :=
            abs_measureReal_sub_le_measureReal_symmDiff
              (hA.inter (hS.measurable hA)).nullMeasurableSet
              (hBm.inter (hS.measurable hBm)).nullMeasurableSet
        _ ≤ μ.real ((A ∆ B) ∪ T^[n] ⁻¹' (A ∆ B)) := by
            refine measureReal_mono ?_
            intro x hx
            simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hx ⊢
            tauto
        _ ≤ μ.real (A ∆ B) + μ.real (T^[n] ⁻¹' (A ∆ B)) := measureReal_union_le _ _
        _ = 2 * μ.real (B ∆ A) := by rw [hpre, symmDiff_comm]; ring
    have h3 : μ.real (B ∩ T^[n] ⁻¹' B) = μ.real B * μ.real B := by
      simp only [measureReal_def]; rw [hn, ENNReal.toReal_mul]
    rw [h3] at h2
    have hA0 : 0 ≤ μ.real A := measureReal_nonneg
    have hA1 : μ.real A ≤ 1 := measureReal_le_one
    have hB0 : 0 ≤ μ.real B := measureReal_nonneg
    have hB1 : μ.real B ≤ 1 := measureReal_le_one
    have h4 : |μ.real B * μ.real B - μ.real A * μ.real A| ≤ 2 * μ.real (B ∆ A) := by
      have : μ.real B * μ.real B - μ.real A * μ.real A =
          (μ.real B - μ.real A) * (μ.real B + μ.real A) := by ring
      rw [this, abs_mul, abs_sub_comm]
      calc |μ.real A - μ.real B| * |μ.real B + μ.real A| ≤ μ.real (B ∆ A) * 2 := by
            refine mul_le_mul h1 ?_ (abs_nonneg _) measureReal_nonneg
            rw [abs_le]; constructor <;> linarith
        _ = 2 * μ.real (B ∆ A) := by ring
    calc |μ.real A - μ.real A * μ.real A|
        ≤ |μ.real A - μ.real B * μ.real B| + |μ.real B * μ.real B - μ.real A * μ.real A| :=
          abs_sub_le _ _ _
      _ ≤ 4 * μ.real (B ∆ A) := by linarith
      _ < 4 * ε := by linarith
  have ha : μ.real A - μ.real A * μ.real A = 0 := by
    by_contra hne
    have hpos : 0 < |μ.real A - μ.real A * μ.real A| := abs_pos.2 hne
    have := key (|μ.real A - μ.real A * μ.real A| / 4) (by positivity)
    linarith
  have hreal : μ.real A = 0 ∨ μ.real A = 1 := by
    have : μ.real A * (1 - μ.real A) = 0 := by rw [← ha]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hreal with h | h
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ A)).1 h)
  · right
    rw [measureReal_def] at h
    exact (ENNReal.toReal_eq_one_iff _).1 h

end Abstract

section Product

variable {ι : Type*} {X : Type*}

def coordShift (g : ι → ι) (ω : ι → X) : ι → X := fun i => ω (g i)

@[simp] theorem coordShift_apply (g : ι → ι) (ω : ι → X) (i : ι) : coordShift g ω i = ω (g i) :=
  rfl

theorem coordShift_iterate (g : ι → ι) (n : ℕ) :
    (coordShift (X := X) g)^[n] = coordShift (g^[n]) := by
  induction n with
  | zero => funext ω; funext i; simp [coordShift]
  | succ n ih =>
    funext ω; funext i
    rw [Function.iterate_succ', Function.comp_apply, ih]
    change ω (g^[n] (g i)) = ω (g^[n + 1] i)
    rw [Function.iterate_succ_apply]

variable [MeasurableSpace X]

theorem measurable_coordShift (g : ι → ι) : Measurable (coordShift (X := X) g) :=
  Measurable.of_eval fun i => measurable_pi_apply (g i)

theorem measurePreserving_coordShift (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {g : ι → ι} (hg : Function.Injective g) (hP : ∀ i, P (g i) = P i) :
    MeasurePreserving (coordShift (X := X) g) (Measure.infinitePi P) (Measure.infinitePi P) := by
  refine ⟨measurable_coordShift g, ?_⟩
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := P) hg
  have hP' : (fun i => P (g i)) = P := funext hP
  rw [hP'] at h
  exact h

theorem infinitePi_inter_preimage_coordShift_cylinder (P : ι → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] {g : ι → ι} (s : Finset ι)
    (hdisj : ∀ i ∈ s, g i ∉ s) {S : Set (s → X)} (hS : MeasurableSet S) :
    Measure.infinitePi P (cylinder s S ∩ coordShift g ⁻¹' cylinder s S) =
      Measure.infinitePi P (cylinder s S) * Measure.infinitePi P (coordShift g ⁻¹' cylinder s S) := by
  classical
  have hdisj' : Disjoint (s.image g) s := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact hdisj i hi hjs
  have hind : iIndepFun (fun (i : ι) (ω : ι → X) => ω i) (Measure.infinitePi P) :=
    iIndepFun_infinitePi (P := P) (X := fun _ x => x) fun _ => measurable_id
  have hst := hind.indepFun_finset s (s.image g) hdisj'.symm fun _ => measurable_pi_apply _
  let ρ : (↥(s.image g) → X) → (↥s → X) :=
    fun v i => v ⟨g i, Finset.mem_image_of_mem g i.2⟩
  have hρ : Measurable ρ := Measurable.of_eval fun i => measurable_pi_apply _
  have hB : cylinder s S = (fun (ω : ι → X) (i : ↥s) => ω i) ⁻¹' S := rfl
  have hB' : coordShift g ⁻¹' cylinder s S =
      (fun (ω : ι → X) (i : ↥(s.image g)) => ω i) ⁻¹' (ρ ⁻¹' S) := by
    ext ω; simp only [Set.mem_preimage, mem_cylinder]; rfl
  rw [hB', hB]
  exact hst.measure_inter_preimage_eq_mul _ _ hS (hρ hS)

theorem measure_eq_zero_or_one_of_coordShift (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {g : ι → ι} (hg : Function.Injective g) (hP : ∀ i, P (g i) = P i)
    (hdis : ∀ s : Finset ι, ∃ n : ℕ, ∀ i ∈ s, g^[n] i ∉ s)
    {A : Set (ι → X)} (hA : MeasurableSet A) (hinv : coordShift g ⁻¹' A = A) :
    Measure.infinitePi P A = 0 ∨ Measure.infinitePi P A = 1 := by
  classical
  refine measure_eq_zero_or_one_of_preimage_eq (C := measurableCylinders fun _ : ι => X)
    isSetRing_measurableCylinders ?_ generateFrom_measurableCylinders.symm
    (measurePreserving_coordShift P hg hP) ?_ hA hinv
  · refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    rw [Set.singleton_subset_iff]
    exact isSetAlgebra_measurableCylinders.univ_mem
  · have hPn : ∀ (n : ℕ) (i : ι), P (g^[n] i) = P i := by
      intro n
      induction n with
      | zero => intro i; rfl
      | succ k ih => intro i; rw [Function.iterate_succ_apply', hP, ih]
    intro B hB
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders B).1 hB
    obtain ⟨n, hn⟩ := hdis s
    refine ⟨n, ?_⟩
    rw [coordShift_iterate,
      infinitePi_inter_preimage_coordShift_cylinder P s hn hS,
      (measurePreserving_coordShift P (hg.iterate n) (hPn n)).measure_preimage
        (MeasurableSet.cylinder s hS).nullMeasurableSet]

end Product

/-- Translation by `t : Site` on `Ranks`. -/
def shiftMarks (t : Site) : Ranks → Ranks := coordShift (fun z ↦ z + t)

theorem shiftMarks_preserving (t : Site) : MeasurePreserving (shiftMarks t) marks marks :=
  measurePreserving_coordShift _ (add_left_injective t) fun _ ↦ rfl

private theorem shift_iterate (t : Site) (n : ℕ) (z : Site) :
    ((fun w : Site ↦ w + t)^[n] z) = (z.1 + n * t.1, z.2 + n * t.2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    ext <;> simp <;> ring

theorem marks_zero_one_of_shift (t : Site) (ht : t ≠ (0, 0)) {A : Set Ranks}
    (hA : MeasurableSet A) (hinv : shiftMarks t ⁻¹' A = A) :
    marks.real A = 0 ∨ marks.real A = 1 := by
  have hdis : ∀ s : Finset Site, ∃ n : ℕ, ∀ z ∈ s, (fun w : Site ↦ w + t)^[n] z ∉ s := by
    intro s
    classical
    let M : ℕ := s.sup fun w ↦ w.1.natAbs + w.2.natAbs
    refine ⟨2 * M + 1, fun z hz hmem ↦ ?_⟩
    have hzM : z.1.natAbs + z.2.natAbs ≤ M := Finset.le_sup (f := fun w : Site ↦ w.1.natAbs + w.2.natAbs) hz
    have hmM : (((fun w : Site ↦ w + t)^[2 * M + 1] z).1.natAbs +
        ((fun w : Site ↦ w + t)^[2 * M + 1] z).2.natAbs) ≤ M :=
      Finset.le_sup (f := fun w : Site ↦ w.1.natAbs + w.2.natAbs) hmem
    rw [shift_iterate] at hmM
    have hne : t.1 ≠ 0 ∨ t.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (Prod.ext h.1 h.2)
    have hmul : ∀ c : ℤ, c ≠ 0 → 2 * M + 1 ≤ ((2 * M + 1 : ℕ) * c).natAbs := by
      intro c hc
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hc)
    rcases hne with h1 | h2
    · have hk := hmul t.1 h1
      omega
    · have hk := hmul t.2 h2
      omega
  have h01 := measure_eq_zero_or_one_of_coordShift
    (fun _ : Site ↦ (volume : Measure unitInterval))
    (add_left_injective t) (fun _ ↦ rfl) hdis hA hinv
  change marks A = 0 ∨ marks A = 1 at h01
  rcases h01 with h | h
  · left; simp [Measure.real, h]
  · right; simp [Measure.real, h]

/-- 90-degree counterclockwise rotation on `Site`. -/
def rot90Site (z : Site) : Site := (-z.2, z.1)

theorem rot90Site_inj : Function.Injective rot90Site := by
  intro a b h
  simp only [rot90Site, Prod.mk.injEq] at h
  exact Prod.ext h.2 (by omega)

/-- 90-degree rotation of `Ranks`. -/
def rot90Marks : Ranks → Ranks := coordShift rot90Site

theorem rot90Marks_preserving : MeasurePreserving rot90Marks marks marks :=
  measurePreserving_coordShift _ rot90Site_inj fun _ ↦ rfl

/-- Almost surely there is no site `z` with `u z = p`. -/
theorem tie_all_null (p : unitInterval) : marks {u : Ranks | ∃ z : Site, u z = p} = 0 := by
  have heq : {u : Ranks | ∃ z : Site, u z = p} = ⋃ z : Site, {u : Ranks | u z = p} := by
    ext u; simp
  rw [heq]
  refine measure_iUnion_null fun z ↦ ?_
  have mp : MeasurePreserving (Function.eval z) marks (volume : Measure unitInterval) :=
    measurePreserving_eval_infinitePi (fun _ : Site ↦ (volume : Measure unitInterval)) z
  have hs : {u : Ranks | u z = p} = Function.eval z ⁻¹' ({p} : Set unitInterval) := rfl
  rw [hs, mp.measure_preimage (measurableSet_singleton p).nullMeasurableSet]
  exact measure_singleton p

end SquareSite.Duality
