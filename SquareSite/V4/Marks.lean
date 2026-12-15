import SquareSite.V4.Product
import SquareSite.Core.Cylinder

/-! Realization of the finite Bernoulli product by the uniform marks of the model. -/

open Filter MeasureTheory Set SquareSite
open scoped Topology unitInterval
namespace V4
noncomputable section

open Classical in
def indicatorObs (P : Finset Site → Prop) : Obs :=
  fun S => if P S then 1 else 0

/-- The event P evaluated on the open mask in V, with site-specific thresholds. -/
def maskEvent (V : Finset Site) (p : Site → ℝ) (P : Finset Site → Prop) : Set Ranks :=
  {ω | P (V.filter fun z => (ω z : ℝ) ≤ p z)}

def markOpen (p : Site → ℝ) (z : Site) : Set Ranks :=
  {ω | (ω z : ℝ) ≤ p z}

theorem markOpen_measurable (p : Site → ℝ) (z : Site) : MeasurableSet (markOpen p z) :=
  measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply z)) measurable_const

theorem markOpen_probability (p : Site → ℝ) (z : Site) (hz : p z ∈ Icc (0 : ℝ) 1) :
    marks.real (markOpen p z) = p z := by
  let r : unitInterval := ⟨p z, hz⟩
  have mp : MeasurePreserving (Function.eval z) marks (volume : Measure unitInterval) :=
    measurePreserving_eval_infinitePi (fun _ : Site => (volume : Measure unitInterval)) z
  have e : markOpen p z = (Function.eval z : Ranks → unitInterval) ⁻¹' Iic r := rfl
  rw [e, mp.measureReal_preimage measurableSet_Iic.nullMeasurableSet, Measure.real,
    unitInterval.volume_Iic, ENNReal.toReal_ofReal r.2.1]

private theorem maskEvent_insert (x : Site) (V : Finset Site) (p : Site → ℝ)
    (P : Finset Site → Prop) :
    maskEvent (insert x V) p P =
      (markOpen p x)ᶜ ∩ maskEvent V p P ∪
      markOpen p x ∩ maskEvent V p (fun S => P (insert x S)) := by
  ext ω
  by_cases h : (ω x : ℝ) ≤ p x <;>
    simp [maskEvent, markOpen, Finset.filter_insert, h]

theorem maskEvent_measurable (V : Finset Site) (p : Site → ℝ) (P : Finset Site → Prop) :
    MeasurableSet (maskEvent V p P) := by
  induction V using Finset.induction_on generalizing P with
  | empty =>
    by_cases h : P ∅ <;> simp [maskEvent, h]
  | @insert x V _ ih =>
    rw [maskEvent_insert]
    exact ((markOpen_measurable p x).compl.inter (ih P)).union
      ((markOpen_measurable p x).inter (ih _))

private theorem one_site_independent {x : Site} {V : Finset Site} (hx : x ∉ V)
    (p : Site → ℝ) (P : Finset Site → Prop) {E : Set Ranks} (hE : MeasurableSet E)
    (hlocal : ∀ ω ω' : Ranks, ω x = ω' x → ω ∈ E → ω' ∈ E) :
    marks.real (E ∩ maskEvent V p P) = marks.real E * marks.real (maskEvent V p P) := by
  apply indep_split {x} hE (maskEvent_measurable V p P)
  · exact fun ω ω' he => hlocal ω ω' (he x rfl)
  · intro ω ω' he h
    have hmask : (V.filter fun z => (ω z : ℝ) ≤ p z) =
        V.filter (fun z => (ω' z : ℝ) ≤ p z) := by
      apply Finset.filter_congr
      intro z hz
      have hzx : z ≠ x := by
        rintro rfl
        exact hx hz
      rw [he z hzx]
    change P (V.filter fun z => (ω' z : ℝ) ≤ p z)
    rw [← hmask]
    exact h

/-- The actual probability obeys the same recursion as mean. There is no
division by either p x or 1 - p x in this identity. -/
theorem maskEvent_probability_insert (x : Site) (V : Finset Site) (hx : x ∉ V)
    (p : Site → ℝ) (hp : p x ∈ Icc (0 : ℝ) 1) (P : Finset Site → Prop) :
    marks.real (maskEvent (insert x V) p P) =
      (1 - p x) * marks.real (maskEvent V p P) +
      p x * marks.real (maskEvent V p (fun S => P (insert x S))) := by
  let Q := fun S : Finset Site => P (insert x S)
  have hdis : Disjoint ((markOpen p x)ᶜ ∩ maskEvent V p P)
      (markOpen p x ∩ maskEvent V p Q) :=
    Set.disjoint_left.mpr fun _ hc ho => hc.1 ho.1
  have hm := markOpen_measurable p x
  have hc := one_site_independent hx p P hm.compl (by
    intro ω ω' he
    simp only [mem_compl_iff, markOpen, mem_ofPred_eq, he, imp_self])
  have ho := one_site_independent hx p Q hm (by
    intro ω ω' he
    simp only [markOpen, mem_ofPred_eq, he, imp_self])
  rw [maskEvent_insert, measureReal_union hdis (hm.inter (maskEvent_measurable V p Q)),
    hc, ho, measureReal_compl hm, probReal_univ, markOpen_probability p x hp]

/-- Arbitrary Boolean events in a finite inhomogeneous Bernoulli model. -/
theorem mean_maskEvent (l : List Site) (hl : l.Nodup) (p : Site → ℝ)
    (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (P : Finset Site → Prop) :
    mean l p (indicatorObs P) = marks.real (maskEvent l.toFinset p P) := by
  induction l generalizing P with
  | nil =>
    by_cases h : P ∅ <;> simp [mean, indicatorObs, maskEvent, h, probReal_univ]
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl
    have hnot : x ∉ l.toFinset := fun h => hx (List.mem_toFinset.mp h)
    rw [mean, List.toFinset_cons, maskEvent_probability_insert x _ hnot p (hp x) P,
      ← ih hl' P, ← ih hl' (fun S => P (insert x S))]
    rfl

end
end V4
