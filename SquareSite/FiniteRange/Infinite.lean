module

public import SquareSite.FiniteRange.Integrated
public import SquareSite.FiniteRange.Exposure
import Mathlib.Data.Int.Interval

/-! Finite boxes exhaust the actual open cluster. This passes the wired differential
inequality to infinite volume without specifying the degree of the graph. -/

@[expose] public section

open MeasureTheory Set Filter Classical
open scoped Topology

namespace SquareSite.FiniteRange

variable {N : Neighbours}

def window (n : ℕ) : Finset Site :=
  (Finset.Icc (-(n:ℤ)) n).product (Finset.Icc (-(n:ℤ)) n)

theorem window_mono : Monotone window := by
  intro n m h z hz
  rcases z with ⟨x,y⟩
  simp [window] at hz ⊢
  omega

theorem window_contains (s : Finset Site) : ∃ n, s ⊆ window n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert z s _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨x,y⟩ := z
    obtain ⟨m,hm⟩ := exists_nat_ge (max (max x (-x)) (max y (-y)))
    have hz : (x,y) ∈ window m := by simp [window]; simp only [max_le_iff] at hm; omega
    exact ⟨max m n, Finset.insert_subset (window_mono (le_max_left ..) hz) (hn.trans (window_mono (le_max_right ..)))⟩

def infiniteEvent (N : Neighbours) (p : unitInterval) : Set Ranks :=
  {u | (Set.ofPred (Path N (occupiedAt p u))).Infinite}

theorem path_finite_iff {o : Site → Bool} {v} : Path N o v ↔ ∃ d : Finset Site, v ∈ inside N d o := by
  constructor
  · intro h
    induction h with
    | origin ho => exact ⟨{(0,0)}, (inside_iff _ _ _).mpr (.origin (by simp [ho]))⟩
    | @step z w path he hw ih =>
      obtain ⟨d,hd⟩ := ih
      refine ⟨insert w d, (inside_iff _ _ _).mpr (.step (Path.mono ?_ ((inside_iff _ _ _).mp hd)) he ?_)⟩
      · intro i hi
        obtain ⟨hmem,ho⟩ := Bool.and_eq_true_iff.mp hi
        simp [Finset.mem_insert_of_mem (of_decide_eq_true hmem),ho]
      · simp [hw]
  · rintro ⟨d,hd⟩
    exact Path.mono (fun _ h ↦ (Bool.and_eq_true_iff.mp h).2) ((inside_iff _ _ _).mp hd)

theorem path_event_measurable (N : Neighbours) (p : unitInterval) (v : Site) :
    MeasurableSet {u | Path N (occupiedAt p u) v} := by
  have eq : {u | Path N (occupiedAt p u) v} = ⋃ d : Finset Site, {u | v ∈ inside N d (occupiedAt p u)} := by
    ext u
    simp [path_finite_iff]
  rw [eq]
  apply MeasurableSet.iUnion
  intro d
  simpa only [inside_rankMask] using
    rankMask_measurable d p (fun a ↦ v ∈ inside N d (fun z ↦ decide (z ∈ a)))

private def wiredEvent (N : Neighbours) (d : Finset Site) (p : unitInterval) : Set Ranks :=
  {u | Escapes N d (d.filter (fun z ↦ occupiedAt p u z = true)) (0,0)}

private theorem wired_shrink {d d' : Finset Site} (hdd : d ⊆ d') (o : Site → Bool) {z}
    (h : Escapes N d' (d'.filter (fun i ↦ o i = true)) z) : Escapes N d (d.filter (fun i ↦ o i = true)) z := by
  induction h with
  | outside hh => exact .outside (fun h ↦ hh (hdd h))
  | @step z w ho he _ ih =>
    by_cases hz : z ∈ d
    · exact .step (Finset.mem_filter.mpr ⟨hz,(Finset.mem_filter.mp ho).2⟩) he ih
    · exact .outside hz

private theorem escape_iff_infinite (N : Neighbours) (p : unitInterval) :
    (⋂ n, wiredEvent N (window n) p) = infiniteEvent N p := by
  ext u
  let o := occupiedAt p u
  simp only [mem_iInter]
  constructor
  · intro hall hf
    let K := hf.toFinset
    obtain ⟨n, hn⟩ := window_contains (insert (0,0) (K ∪ K.biUnion N))
    have impossible {z} (h : Escapes N (window n) ((window n).filter (fun x ↦ o x = true)) z) :
        (z = (0,0) ∨ ∃ v, Path N o v ∧ z ∈ N v) → False := by
      induction h with
      | outside hout =>
        rintro (rfl | ⟨v,hv,he⟩)
        · exact hout (hn (Finset.mem_insert_self ..))
        · exact hout (hn (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨v,hf.mem_toFinset.mpr hv,he⟩))))
      | step ho he _ ih =>
        intro prev
        have hz := (Finset.mem_filter.mp ho).2
        rcases prev with rfl | ⟨v,hv,ev⟩
        · exact ih (Or.inr ⟨_,.origin hz,he⟩)
        · exact ih (Or.inr ⟨_,.step hv ev hz,he⟩)
    exact impossible (hall n) (Or.inl rfl)
  · intro hi n
    let d := window n
    have pref {z} (hr : Path N o z) :
        Escapes N d (d.filter (fun i ↦ o i = true)) z → u ∈ wiredEvent N d p := by
      induction hr with
      | origin _ => exact id
      | @step v w path he _ ih =>
        intro esc
        by_cases hv : v ∈ d
        · exact ih (.step (Finset.mem_filter.mpr ⟨hv,path.isOpen⟩) he esc)
        · exact ih (.outside hv)
    by_contra hn
    exact hi (d.finite_toSet.subset (fun z (hr : Path N o z) ↦
      by_contra fun hout ↦ hn (pref hr (.outside hout))))

theorem arm_limit (N : Neighbours) (p : unitInterval) :
    Tendsto (fun n ↦ armProbability N (window n) p) atTop (𝓝 (marks.real (infiniteEvent N p))) := by
  have hm (n) : MeasurableSet (wiredEvent N (window n) p) :=
    rankMask_measurable _ _ (fun a ↦ Escapes N (window n) a (0,0))
  have ant : Antitone (fun n ↦ wiredEvent N (window n) p) :=
    fun _ _ h _ hu ↦ wired_shrink (window_mono h) _ hu
  have h := (ENNReal.tendsto_toReal (measure_ne_top marks _)).comp
    (tendsto_measure_iInter_atTop (μ := marks) (fun n ↦ (hm n).nullMeasurableSet)
      ant ⟨0, measure_ne_top _ _⟩)
  have mm (n) : armProbability N (window n) p = marks.real (wiredEvent N (window n) p) :=
    maskMean_event _ _ (fun a ↦ Escapes N (window n) a (0,0))
  simpa only [mm, escape_iff_infinite, Function.comp_def, measureReal_def] using h

/-- Extinction at a strictly larger density gives a finite exit witness at q. -/
theorem certificate_of_extinction {q t : unitInterval} (hqt : q < t) (ht : (t : ℝ) < 1)
    (hzero : marks.real (infiniteEvent N t) = 0) :
    ∃ d : Finset Site, (0,0) ∈ d ∧ potential N d q < 1 := by
  by_contra! hn
  have le : (t : ℝ)-q ≤ (1-(q : ℝ))*marks.real (infiniteEvent N t) := by
    apply ge_of_tendsto ((arm_limit N t).const_mul (1-(q : ℝ)))
    exact Eventually.of_forall fun n ↦ finite_arm_lower N hqt.le ht hn (window n) (by simp [window])
  rw [hzero, mul_zero] at le
  exact (sub_pos.mpr (show (q : ℝ) < t from hqt)).not_ge le

end SquareSite.FiniteRange
