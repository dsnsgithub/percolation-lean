import SquareSite.Duality.Identity

/-! Matching coordinates and the parity compression of a nearest-neighbour path. -/

open MeasureTheory Set SquareSite SquareSite.Comparison
open scoped unitInterval

namespace V4

def embed (z : Site) : Site := (z.1 - z.2, z.1 + z.2)
def unembed (z : Site) : Site := ((z.1 + z.2) / 2, (z.2 - z.1) / 2)

@[simp] theorem unembed_embed (z : Site) : unembed (embed z) = z := by
  ext <;> simp only [unembed, embed] <;> omega

theorem embed_injective : Function.Injective embed :=
  Function.LeftInverse.injective unembed_embed

@[simp] theorem embed_even (z : Site) : ((embed z).1 + (embed z).2) % 2 = 0 := by
  simp only [embed]
  omega

theorem embed_unembed {z : Site} (hz : (z.1 + z.2) % 2 = 0) :
    embed (unembed z) = z := by
  ext <;> simp only [unembed, embed] <;> omega

theorem neighbor_flip {a b : Site} (h : Adj a b) :
    (b.1 + b.2) % 2 ≠ (a.1 + a.2) % 2 := by
  have hs := (mem_neighbors_iff_adj _ _).mpr h
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hs
  omega

private theorem steps_of_matching {u v : Site} (h : matchingAdjacent u v) :
    ∃ m, Adj (embed u) m ∧ Adj m (embed v) := by
  simp only [matchingAdjacent, ne_eq, Prod.ext_iff] at h
  have cases :
      (v.1 = u.1 + 1 ∧ v.2 ≤ u.2) ∨ (v.1 = u.1 - 1 ∧ u.2 ≤ v.2) ∨
      (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 ∧ v.2 = u.2 - 1) ∨
      (v.1 = u.1 + 1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 - 1 ∧ v.2 = u.2 - 1) := by
    omega
  simp only [← mem_neighbors_iff_adj]
  rcases cases with hl | hl | hl | hl | hl | hl
  · refine ⟨((embed u).1 + 1, (embed u).2), ?_⟩
    simp [neighbors, embed]; omega
  · refine ⟨((embed u).1 - 1, (embed u).2), ?_⟩
    simp [neighbors, embed]; omega
  · refine ⟨((embed u).1 - 1, (embed u).2), ?_⟩
    simp [neighbors, embed]; omega
  · refine ⟨((embed u).1 + 1, (embed u).2), ?_⟩
    simp [neighbors, embed]; omega
  · refine ⟨((embed u).1, (embed u).2 + 1), ?_⟩
    simp [neighbors, embed]; omega
  · refine ⟨((embed u).1, (embed u).2 - 1), ?_⟩
    simp [neighbors, embed]; omega

theorem matching_of_steps {u v m : Site} (h₁ : Adj (embed u) m)
    (h₂ : Adj m (embed v)) (hne : u ≠ v) : matchingAdjacent u v := by
  have h₁' := (mem_neighbors_iff_adj _ _).mpr h₁
  have h₂' := (mem_neighbors_iff_adj _ _).mpr h₂
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, embed] at h₁' h₂'
  exact ⟨hne, by omega⟩

/-- Every matching step becomes two steps through an open odd site. -/
theorem lift_star_path {o : Site → Prop} {u v : Site}
    (hodd : ∀ z : Site, (z.1 + z.2) % 2 ≠ 0 → o z)
    (h : openPath matchingAdjacent (fun z => o (embed z)) u v) :
    openPath Adj o (embed u) (embed v) := by
  refine ⟨h.1, ?_⟩
  have hp := h.2
  clear h
  induction hp with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨m, hm, hm'⟩ := steps_of_matching hab.1
    have odd := neighbor_flip hm
    rw [embed_even] at odd
    exact (ih.tail ⟨hm, hodd m odd⟩).tail ⟨hm', hab.2⟩

/-- Project every other vertex, omitting any immediate two-step backtracking. -/
theorem project_square_path {o : Site → Prop} {u v : Site}
    (h : openPath Adj o (embed u) (embed v)) :
    openPath matchingAdjacent (fun z => o (embed z)) u v := by
  have project (w : Site) (hw : Relation.ReflTransGen (fun a b => Adj a b ∧ o b) (embed u) w) :
      ∃ a, openPath matchingAdjacent (fun z => o (embed z)) u a ∧
        (embed a = w ∨ Adj (embed a) w) := by
    induction hw with
    | refl => exact ⟨u, ⟨h.1, .refl⟩, Or.inl rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨a, ha, he | he⟩ := ih
      · exact ⟨a, ha, Or.inr (he.symm ▸ hxy.1)⟩
      · have odd := neighbor_flip he
        rw [embed_even] at odd
        have flip := neighbor_flip hxy.1
        have even : (y.1 + y.2) % 2 = 0 := by omega
        have eq := embed_unembed even
        refine ⟨unembed y, ?_, Or.inl eq⟩
        by_cases e : a = unembed y
        · exact e ▸ ha
        · exact ⟨ha.1, ha.2.tail ⟨matching_of_steps he (by rw [eq]; exact hxy.1) e,
            by change o (embed (unembed y)); rw [eq]; exact hxy.2⟩⟩
  obtain ⟨a, ha, e | e⟩ := project _ h.2
  · exact embed_injective e ▸ ha
  · have flip := neighbor_flip e
    simp only [embed_even, ne_eq, not_true_eq_false] at flip

/-- Coupled model. Odd sites are open, even sites read the original matching marks. -/
def coupledOpen (q : unitInterval) (ω : Ranks) (z : Site) : Prop :=
  (z.1 + z.2) % 2 ≠ 0 ∨ ω (unembed z) ≤ q

/-- Independent site marks at all square-lattice sites, with odd sites forced open. -/
def endpointOpen (q : unitInterval) (ω : Ranks) (z : Site) : Prop :=
  (z.1 + z.2) % 2 ≠ 0 ∨ ω z ≤ q

theorem endpointOpen_iff_threshold (q : unitInterval) (ω : Ranks) (z : Site) :
    endpointOpen q ω z ↔ ω z ≤ if (z.1 + z.2) % 2 = 1 then (1 : unitInterval) else q := by
  by_cases h : (z.1 + z.2) % 2 = 1
  · rw [ite_eq_left h]
    exact iff_of_true (Or.inl (by omega)) (ω z).2.2
  · have hz : (z.1 + z.2) % 2 = 0 := by omega
    simp [endpointOpen, hz]

def evenMarks (ω : Ranks) : Ranks := fun z => ω (embed z)

theorem evenMarks_preserving : MeasurePreserving evenMarks marks marks := by
  refine ⟨Measurable.of_eval fun z => measurable_pi_apply (embed z), ?_⟩
  unfold marks
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Site => (volume : Measure unitInterval)) embed_injective

theorem coupling_eq (q : unitInterval) (ω : Ranks) :
    coupledOpen q (evenMarks ω) = endpointOpen q ω := by
  funext z
  by_cases h : (z.1 + z.2) % 2 = 0
  · simp [coupledOpen, endpointOpen, evenMarks, embed_unembed h, h]
  · simp [coupledOpen, endpointOpen, h]

/-- Any measurable test of the coupled configuration has the same probability
when evaluated on the independently marked endpoint configuration. -/
theorem endpoint_same_law (q : unitInterval) (P : (Site → Prop) → Prop)
    (hm : MeasurableSet {ω : Ranks | P (coupledOpen q ω)}) :
    marks.real {ω : Ranks | P (endpointOpen q ω)} =
      marks.real {ω : Ranks | P (coupledOpen q ω)} := by
  have heq : {ω : Ranks | P (endpointOpen q ω)} =
      evenMarks ⁻¹' {ω : Ranks | P (coupledOpen q ω)} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, coupling_eq]
  unfold Measure.real
  rw [heq, evenMarks_preserving.measure_preimage hm.nullMeasurableSet]

end V4
