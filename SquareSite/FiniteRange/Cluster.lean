module

public import SquareSite.Core.Bernoulli

/-! Open paths and finite exit probabilities for a prescribed finite neighbourhood
at each site. The vertices of the underlying graph are lattice coordinates. -/

@[expose] public section

open Set MeasureTheory Classical

namespace SquareSite.FiniteRange

abbrev Neighbours := Site → Finset Site

inductive Path (N : Neighbours) (o : Site → Bool) : Site → Prop
  | origin (h : o (0,0) = true) : Path N o (0,0)
  | step {u v} (path : Path N o u) (edge : v ∈ N u) (h : o v = true) : Path N o v

variable {N : Neighbours}

theorem Path.isOpen {o : Site → Bool} {z} (h : Path N o z) : o z = true := by cases h <;> assumption

theorem Path.origin_open {o : Site → Bool} {z} (h : Path N o z) : o (0,0) = true := by
  induction h <;> assumption

theorem Path.mono {o o' : Site → Bool} (ho : ∀ z, o z = true → o' z = true) {z}
    (h : Path N o z) : Path N o' z := by
  induction h with
  | origin h => exact .origin (ho _ h)
  | step _ he h ih => exact .step ih he (ho _ h)

open Classical in
noncomputable def inside (N : Neighbours) (d : Finset Site) (o : Site → Bool) : Finset Site :=
  d.filter fun z ↦ Path N (fun v ↦ decide (v ∈ d) && o v) z

theorem inside_iff (d : Finset Site) (o : Site → Bool) (z : Site) :
    z ∈ inside N d o ↔ Path N (fun v ↦ decide (v ∈ d) && o v) z :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr
    ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h.isOpen).1, h⟩⟩

theorem inside_subset (d : Finset Site) (o : Site → Bool) : inside N d o ⊆ d := Finset.filter_subset ..

def exits (N : Neighbours) (d k : Finset Site) := k.biUnion N \ d

def exposed (N : Neighbours) (d k : Finset Site) := k ∪ (k.biUnion N ∩ d)

noncomputable def potential (N : Neighbours) (d : Finset Site) (p : ℝ) : ℝ :=
  maskMean d p fun a ↦ ((exits N d (inside N d (fun z ↦ decide (z ∈ a)))).card : ℝ)

theorem inside_mono {d : Finset Site} {o o' : Site → Bool} (h : ∀ v, o v = true → o' v = true) :
    inside N d o ⊆ inside N d o' := by
  intro z hz
  apply (inside_iff d o' z).mpr (Path.mono _ ((inside_iff d o z).mp hz))
  intro v hv
  obtain ⟨hd,ho⟩ := Bool.and_eq_true_iff.mp hv
  exact Bool.and_eq_true_iff.mpr ⟨hd,h v ho⟩

theorem exits_mono {d k l : Finset Site} (h : k ⊆ l) : exits N d k ⊆ exits N d l :=
  fun _ hx ↦ by
    obtain ⟨hb,ho⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v,h hv,he⟩,ho⟩

theorem inside_rankMask (d : Finset Site) (p : unitInterval) (u : Ranks) :
    inside N d (fun z ↦ decide (z ∈ d.filter (fun i ↦ occupiedAt p u i = true))) =
      inside N d (occupiedAt p u)  := by
  have eq : (fun v ↦ decide (v ∈ d) && decide (v ∈ d.filter (fun i ↦ occupiedAt p u i = true))) =
      (fun v ↦ decide (v ∈ d) && occupiedAt p u v) := by
    funext v
    by_cases hv : v ∈ d <;> simp [hv]
  unfold inside
  rw [eq]

theorem maskMean_sum {ι : Type*} (s : Finset ι) (d : Finset Site) (p : ℝ) (f : ι → Finset Site → ℝ) :
    maskMean d p (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, maskMean d p (f i) := by
  simp only [maskMean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem potential_eq_sum (N : Neighbours) (d : Finset Site) (p : unitInterval) :
    potential N d p = ∑ x ∈ exits N d d, marks.real {u | x ∈ exits N d (inside N d (occupiedAt p u))} := by
  classical
  let e := fun a : Finset Site ↦ exits N d (inside N d (fun z ↦ decide (z ∈ a)))
  have count (a) : ((e a).card : ℝ) = ∑ x ∈ exits N d d, if x ∈ e a then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (exits_mono (inside_subset d _))]
    simp [e]
  change maskMean d p (fun a ↦ ((e a).card : ℝ)) = _
  simp_rw [count]
  rw [maskMean_sum (f := fun x a ↦ if x ∈ e a then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro x _
  rw [maskMean_event]
  simp only [e, inside_rankMask]

theorem potential_mono (N : Neighbours) (d : Finset Site) : Monotone (fun p : unitInterval ↦ potential N d p) := by
  intro p q hpq
  dsimp only
  rw [potential_eq_sum, potential_eq_sum]
  apply Finset.sum_le_sum
  intro x _
  exact measureReal_mono (fun u hu ↦ exits_mono (inside_mono (fun z h ↦
    (show occupiedAt q u z = true from decide_eq_true ((show u z ≤ p from of_decide_eq_true h).trans hpq)))) hu)
    (measure_ne_top _ _)

end SquareSite.FiniteRange
