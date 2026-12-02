module

public import SquareSite.Exit.Probability
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-! Finite Bernoulli expectations and the site version of Russo's differentiation formula. -/

@[expose] public section

open MeasureTheory Set

namespace SquareSite

/-- Expectation over the open mask in a finite set of sites. -/
def maskMean (d : Finset Site) (p : ℝ) (f : Finset Site → ℝ) : ℝ :=
  ∑ a ∈ d.powerset, (p^a.card * (1-p)^(d\a).card) * f a

theorem maskMean_congr {d : Finset Site} {p : ℝ} {f g : Finset Site → ℝ}
    (h : ∀ a ⊆ d, f a = g a) : maskMean d p f = maskMean d p g :=
  Finset.sum_congr rfl fun a ha ↦ congrArg (_ * ·) (h a (Finset.mem_powerset.mp ha))

theorem maskMean_mono (d : Finset Site) (p : unitInterval) {f g : Finset Site → ℝ}
    (h : ∀ a ⊆ d, f a ≤ g a) : maskMean d p f ≤ maskMean d p g :=
  Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (h a (Finset.mem_powerset.mp ha))
    (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))

@[simp] theorem maskMean_empty (p : ℝ) (f : Finset Site → ℝ) : maskMean ∅ p f = f ∅ := by
  simp [maskMean]

/-- Reveal one site, leaving all other coordinates independent. -/
theorem maskMean_insert {d : Finset Site} {z : Site} (hz : z ∉ d) (p : ℝ) (f : Finset Site → ℝ) :
    maskMean (insert z d) p f = (1-p)*maskMean d p f +
      p*maskMean d p (fun a ↦ f (insert z a)) := by
  unfold maskMean
  rw [Finset.sum_powerset_insert hz, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    have hza : z ∉ a := fun h ↦ hz (Finset.mem_powerset.mp ha h)
    have hzd : z ∉ d \ a := fun h ↦ hz (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_of_notMem _ hza, Finset.card_insert_of_notMem hzd, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro a ha
    have hza : z ∉ a := fun h ↦ hz (Finset.mem_powerset.mp ha h)
    have hd : insert z d \ insert z a = d \ a := by ext x; simp; grind
    rw [hd, Finset.card_insert_of_notMem hza, pow_succ]
    ring

@[simp] theorem maskMean_const (d : Finset Site) (p c : ℝ) :
    maskMean d p (fun _ ↦ c) = c := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert z d hz ih => rw [maskMean_insert hz, ih]; ring

theorem maskMean_add (d : Finset Site) (p : ℝ) (f g : Finset Site → ℝ) :
    maskMean d p (fun a ↦ f a + g a) = maskMean d p f + maskMean d p g := by
  simp [maskMean, mul_add, Finset.sum_add_distrib]

theorem maskMean_sub (d : Finset Site) (p : ℝ) (f g : Finset Site → ℝ) :
    maskMean d p (fun a ↦ f a - g a) = maskMean d p f - maskMean d p g := by
  simp [maskMean, mul_sub, Finset.sum_sub_distrib]

/-- For an increasing indicator this counts the closed sites whose opening makes the event occur. -/
def openingGain (d : Finset Site) (f : Finset Site → ℝ) (a : Finset Site) : ℝ :=
  ∑ z ∈ d, (f (insert z a) - f a)

private theorem gain_after_opening {d : Finset Site} {z : Site} (hz : z ∉ d)
    (f : Finset Site → ℝ) (a : Finset Site) :
    openingGain (insert z d) f (insert z a) =
      openingGain d (fun b ↦ f (insert z b)) a := by
  simp only [openingGain, Finset.sum_insert hz, Finset.insert_idem, sub_self, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.insert_comm i z]

/-- The derivative identity is polynomial, including at p=0 and p=1. -/
theorem maskMean_russo (d : Finset Site) (f : Finset Site → ℝ) (p : ℝ) :
    ∃ r, HasDerivAt (fun t ↦ maskMean d t f) r p ∧
      (1-p)*r = maskMean d p (openingGain d f) := by
  induction d using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨0, by simpa using (hasDerivAt_const p (f ∅)), by simp [openingGain]⟩
  | insert z d hz ih =>
    let g := fun a ↦ f (insert z a)
    obtain ⟨r, hr, hr'⟩ := ih f
    obtain ⟨s, hs, hs'⟩ := ih g
    have diff := (((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)).fun_mul hr).fun_add
      ((hasDerivAt_id' p).fun_mul hs)
    refine ⟨(0-1)*maskMean d p f + (1-p)*r + (1*maskMean d p g + p*s), ?_, ?_⟩
    · simpa only [maskMean_insert hz, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq, g] using diff
    · rw [maskMean_insert hz]
      have hclosed : maskMean d p (openingGain (insert z d) f) =
          maskMean d p g - maskMean d p f + maskMean d p (openingGain d f) := by
        change maskMean d p (fun a ↦ openingGain (insert z d) f a) = _
        simp only [openingGain, Finset.sum_insert hz]; rw [maskMean_add, maskMean_sub]
        rfl
      simp_rw [gain_after_opening hz]
      rw [hclosed, ← hr', ← hs']
      dsimp [g]
      ring

theorem rankMask_event (d : Finset Site) (p : unitInterval) (P : Finset Site → Prop)
    [DecidablePred P] : {u | P (d.filter (fun z ↦ occupiedAt p u z = true))} =
      ⋃ a ∈ d.powerset.filter P, pattern p d a := by
  ext u
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), h⟩,
      pattern_mem.mpr ?_⟩
    intro z hz
    simp [hz]
  · rintro ⟨a, ha, h⟩
    obtain ⟨had, hp⟩ := Finset.mem_filter.mp ha
    convert hp using 1
    ext z
    by_cases hz : z ∈ d
    · simp [hz, pattern_mem.mp h z hz]
    · simp [hz, show z ∉ a from fun h ↦ hz (Finset.mem_powerset.mp had h)]

theorem rankMask_measurable (d : Finset Site) (p : unitInterval) (P : Finset Site → Prop)
    [DecidablePred P] : MeasurableSet {u | P (d.filter (fun z ↦ occupiedAt p u z = true))} := by
  rw [rankMask_event]
  exact (d.powerset.filter P).measurableSet_biUnion (fun a _ ↦ pattern_measurable p d a)

/-- Probability that the observed mask in d has property P. -/
theorem maskMean_event (d : Finset Site) (p : unitInterval) (P : Finset Site → Prop)
    [DecidablePred P] :
    maskMean d p (fun a ↦ if P a then 1 else 0) =
      marks.real {u | P (d.filter (fun z ↦ occupiedAt p u z = true))} := by
  let family := d.powerset.filter P
  rw [rankMask_event, measure_pattern_family p d family (fun a ha ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)]
  simp [maskMean, family, Finset.sum_filter, mul_ite]

/-- The polynomial counts distinct exterior sites averaged over the actual interior open mask. -/
theorem maskMean_exits (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    maskMean d p (fun a ↦ ((exits d (insideCluster d (fun z ↦ decide (z ∈ a)))).card : ℝ)) =
      exitCost d (p : ℝ) := by
  classical
  let E := fun (a : Finset Site) ↦ exits d (insideCluster d (fun z ↦ decide (z ∈ a)))
  have sub (a) : E a ⊆ exits d d := exits_mono d (insideCluster_subset ..)
  have count (a) : ((E a).card : ℝ) = ∑ x ∈ exits d d, if x ∈ E a then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub a)]
    simp
  change maskMean d p (fun a ↦ ((E a).card : ℝ)) = _
  simp_rw [count]
  rw [exitCost_eq_sum d hd, maskMean]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  change maskMean d p (fun a ↦ if x ∈ E a then 1 else 0) = _
  rw [maskMean_event]
  congr 1
  ext u
  change x ∈ exits d (insideCluster d _) ↔ x ∈ exits d (insideCluster d _)
  simp [insideCluster]

end SquareSite
