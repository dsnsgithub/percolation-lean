module

public import SquareSite.Exit.Probability
public import Mathlib.Probability.Independence.InfinitePi

/-! Events determined by finitely many sites, and independence of events determined by
disjoint sets of sites. These are generic tools for the sharpness argument. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators unitInterval

namespace SquareSite

/-- The occupancy function of a finite mask. -/
def maskOcc (a : Finset Site) : Site → Bool := fun z ↦ decide (z ∈ a)

/-- A property of occupancy functions that only looks at the sites of `F`. -/
def DependsOnly (F : Finset Site) (P : (Site → Bool) → Prop) : Prop :=
  ∀ o o' : Site → Bool, (∀ z ∈ F, o z = o' z) → P o → P o'

open Classical in
/-- The masks of `F` satisfying `P`. -/
noncomputable def cylMasks (F : Finset Site) (P : (Site → Bool) → Prop) : Finset (Finset Site) :=
  F.powerset.filter fun a ↦ P (maskOcc a)

/-- The polynomial giving the probability of a finitely determined event. -/
noncomputable def cylPoly (F : Finset Site) (P : (Site → Bool) → Prop) (x : ℝ) : ℝ :=
  ∑ a ∈ cylMasks F P, x ^ a.card * (1 - x) ^ (F \ a).card

theorem mem_cylMasks {F : Finset Site} {P : (Site → Bool) → Prop} {a : Finset Site} :
    a ∈ cylMasks F P ↔ a ⊆ F ∧ P (maskOcc a) := by
  classical
  simp [cylMasks]

theorem cyl_event_eq {F : Finset Site} {P : (Site → Bool) → Prop} (hP : DependsOnly F P)
    (p : unitInterval) :
    {u : Ranks | P (occupiedAt p u)} = ⋃ a ∈ cylMasks F P, pattern p F a := by
  classical
  ext u
  simp only [mem_ofPred_eq, mem_iUnion, mem_cylMasks]
  constructor
  · intro h
    refine ⟨F.filter fun z ↦ occupiedAt p u z = true, ⟨Finset.filter_subset _ _, hP _ _ ?_ h⟩,
      pattern_mem.mpr ?_⟩
    · intro z hz
      simp [maskOcc, hz]
    · intro z hz
      simp [hz]
  · rintro ⟨a, ⟨_, hPa⟩, hu⟩
    exact hP _ _ (fun z hz ↦ ((pattern_mem.mp hu) z hz).symm) hPa

theorem cyl_measurable {F : Finset Site} {P : (Site → Bool) → Prop} (hP : DependsOnly F P)
    (p : unitInterval) : MeasurableSet {u : Ranks | P (occupiedAt p u)} := by
  rw [cyl_event_eq hP]
  exact Finset.measurableSet_biUnion _ (fun a _ ↦ pattern_measurable p _ a)

theorem cyl_mass {F : Finset Site} {P : (Site → Bool) → Prop} (hP : DependsOnly F P)
    (p : unitInterval) : marks.real {u : Ranks | P (occupiedAt p u)} = cylPoly F P (p : ℝ) := by
  rw [cyl_event_eq hP]
  exact measure_pattern_family p F _ (fun a ha ↦ (mem_cylMasks.mp ha).1)

open Classical in
private noncomputable def fillOutside (A : Set Site) (r : A → unitInterval) : Ranks :=
  fun z ↦ if h : z ∈ A then r ⟨z, h⟩ else 1

private theorem fillOutside_measurable (A : Set Site) : Measurable (fillOutside A) := by
  classical
  apply measurable_pi_iff.mpr
  intro z
  unfold fillOutside
  by_cases h : z ∈ A
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp only [h, dite_false]
    exact measurable_const

private theorem fill_restrict (A : Set Site) {E : Set Ranks}
    (d : ∀ u v : Ranks, (∀ z ∈ A, u z = v z) → u ∈ E → v ∈ E) :
    (fun (u : Ranks) (z : A) ↦ u z) ⁻¹' (fillOutside A ⁻¹' E) = E := by
  ext u
  simp only [mem_preimage]
  constructor
  · exact d _ _ (fun z hz ↦ by simp [fillOutside, hz])
  · exact d _ _ (fun z hz ↦ by simp [fillOutside, hz])

/-- Events determined by complementary sets of sites are independent. -/
theorem indep_split (A : Set Site) {E₁ E₂ : Set Ranks} (h₁ : MeasurableSet E₁)
    (h₂ : MeasurableSet E₂)
    (d₁ : ∀ u v : Ranks, (∀ z ∈ A, u z = v z) → u ∈ E₁ → v ∈ E₁)
    (d₂ : ∀ u v : Ranks, (∀ z ∈ Aᶜ, u z = v z) → u ∈ E₂ → v ∈ E₂) :
    marks.real (E₁ ∩ E₂) = marks.real E₁ * marks.real E₂ := by
  have ind : iIndepFun (fun (i : Site) (u : Ranks) ↦ u i) marks :=
    iIndepFun_infinitePi (P := fun _ : Site ↦ (volume : Measure unitInterval))
      (X := fun _ v ↦ v) (fun _ ↦ measurable_id)
  have hi := iIndepFun.indepFun_set A Aᶜ disjoint_compl_right ind
    (fun i ↦ measurable_pi_apply i)
  have h := hi.measure_inter_preimage_eq_mul (fillOutside A ⁻¹' E₁) (fillOutside Aᶜ ⁻¹' E₂)
    (h₁.preimage (fillOutside_measurable A)) (h₂.preimage (fillOutside_measurable Aᶜ))
  rw [fill_restrict A d₁, fill_restrict Aᶜ d₂] at h
  rw [measureReal_def, h, ENNReal.toReal_mul]
  rfl

end SquareSite
