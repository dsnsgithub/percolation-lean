module

public import SquareSite.Russo
public import SquareSite.Decay
public import Mathlib.Analysis.Calculus.MeanValue

/-! The Duminil-Copin–Tassion differential inequality for site percolation, with the
repository's `exitCost` playing the role of `φ_p(S)`.

`Escapes o n z` says that some path from `z` reaches the outside of `ball (n+1)` through
open sites, where the state of `z` itself is ignored. The set of non-escaping sites of the
ball is a stopping set: it is determined by the sites outside it. Every exterior neighbour
of the open origin cluster inside this set is closed and pivotal. Russo's formula then gives
`(1-p) g'(p) ≥ 1 - g(p)` whenever every finite domain has at least one expected exit. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators unitInterval Topology

namespace SquareSite

/-- A path from `z` to the outside of `ball (n+1)` whose sites after `z` are open. -/
inductive Escapes (o : Site → Bool) (n : ℕ) : Site → Prop
  | out {z : Site} (h : z ∉ ball (n+1)) : Escapes o n z
  | step {z w : Site} (hw : w ∈ neighbors z) (ho : o w = true) (h : Escapes o n w) :
      Escapes o n z

theorem Escapes.mono {o o' : Site → Bool} {n : ℕ} (h : ∀ z, o z = true → o' z = true)
    {z : Site} (he : Escapes o n z) : Escapes o' n z := by
  induction he with
  | out h => exact .out h
  | step hw ho _ ih => exact .step hw (h _ ho) ih

theorem Escapes.congr {o o' : Site → Bool} {n : ℕ} (h : ∀ z ∈ ball (n+2), o z = o' z)
    {z : Site} (he : Escapes o n z) : Escapes o' n z := by
  induction he with
  | out h => exact .out h
  | @step z w hw ho _ ih =>
    by_cases hz : z ∈ ball (n+1)
    · exact .step hw ((h w (neighbor_mem_ball hz hw)).symm.trans ho) ih
    · exact .out hz

@[expose] def escapeProp (n : ℕ) (o : Site → Bool) : Prop := Escapes o n (0,0)

theorem escapeProp_dependsOnly (n : ℕ) : DependsOnly (ball (n+2)) (escapeProp n) :=
  fun _ _ h he ↦ Escapes.congr h he

theorem escapeProp_increasing (n : ℕ) : IncreasingProp (escapeProp n) :=
  fun _ _ h he ↦ Escapes.mono h he

@[expose] noncomputable def escProb (p : unitInterval) (n : ℕ) : ℝ :=
  marks.real {u | escapeProp n (occupiedAt p u)}

theorem escProb_eq_poly (p : unitInterval) (n : ℕ) :
    escProb p n = cylPoly (ball (n+2)) (escapeProp n) (p : ℝ) :=
  cyl_mass (escapeProp_dependsOnly n) p

theorem escProb_mono (n : ℕ) : Monotone (fun p ↦ escProb p n) := by
  intro p q hpq
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u hu
  apply Escapes.mono _ hu
  intro z hz
  exact decide_eq_true (le_trans (of_decide_eq_true hz) hpq)

open Classical in
/-- The non-escaping sites of the ball. -/
noncomputable def stopSet (n : ℕ) (o : Site → Bool) : Finset Site :=
  (ball (n+1)).filter fun z ↦ ¬ Escapes o n z

theorem mem_stopSet {n : ℕ} {o : Site → Bool} {z : Site} :
    z ∈ stopSet n o ↔ z ∈ ball (n+1) ∧ ¬ Escapes o n z := by
  classical
  simp [stopSet]

theorem stopSet_dependsOnly (n : ℕ) (S : Finset Site) :
    DependsOnly (ball (n+2)) (fun o ↦ stopSet n o = S) := by
  intro o o' h hS
  rw [← hS]
  ext z
  simp only [mem_stopSet]
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨hz, fun he' ↦ he (Escapes.congr h he')⟩
  · rintro ⟨hz, he⟩
    exact ⟨hz, fun he' ↦ he (Escapes.congr (fun z hz ↦ (h z hz).symm) he')⟩

/-- The non-escaping set is a stopping set: it does not depend on the sites inside it. -/
theorem stopSet_insensitive {n : ℕ} {o o' : Site → Bool} {S : Finset Site}
    (hS : stopSet n o = S) (h : ∀ z, z ∉ S → o z = o' z) : stopSet n o' = S := by
  have notin : ∀ z, Escapes o n z → z ∉ S := by
    intro z he hz
    rw [← hS, mem_stopSet] at hz
    exact hz.2 he
  have A : ∀ z, Escapes o n z → Escapes o' n z := by
    intro z he
    induction he with
    | out h => exact .out h
    | @step z w hw ho hew ih => exact .step hw ((h w (notin w hew)).symm.trans ho) ih
  have B : ∀ z, Escapes o' n z → Escapes o n z := by
    intro z he
    induction he with
    | out h => exact .out h
    | @step z w hw ho hew ih => exact .step hw ((h w (notin w ih)).trans ho) ih
  ext z
  rw [mem_stopSet]
  constructor
  · rintro ⟨hz, he⟩
    by_contra hzS
    have : z ∉ stopSet n o := hS ▸ hzS
    rw [mem_stopSet] at this
    push Not at this
    exact he (A z (this hz))
  · intro hzS
    have hz := hzS
    rw [← hS, mem_stopSet] at hz
    exact ⟨hz.1, fun he ↦ hz.2 (B z he)⟩

@[expose] def stopEvent (p : unitInterval) (n : ℕ) (S : Finset Site) : Set Ranks :=
  {u | stopSet n (occupiedAt p u) = S}

theorem stopEvent_measurable (p : unitInterval) (n : ℕ) (S : Finset Site) :
    MeasurableSet (stopEvent p n S) := cyl_measurable (stopSet_dependsOnly n S) p

theorem exitEvent_dependsOnly (S : Finset Site) (x : Site) :
    DependsOnly S (fun o ↦ x ∈ exits S (insideCluster S o)) := by
  intro o o' h hx
  have e : insideCluster S o = insideCluster S o' := by
    unfold insideCluster
    congr 1
    funext z
    by_cases hz : z ∈ S
    · simp [hz, h z hz]
    · simp [hz]
  rw [← e]
  exact hx

theorem exitEvent_measurable' (S : Finset Site) (p : unitInterval) (x : Site) :
    MeasurableSet (exitEvent S p x) := cyl_measurable (exitEvent_dependsOnly S x) p

theorem stop_exit_indep (p : unitInterval) (n : ℕ) (S : Finset Site) (x : Site) :
    marks.real (exitEvent S p x ∩ stopEvent p n S) =
      marks.real (exitEvent S p x) * marks.real (stopEvent p n S) := by
  apply indep_split (S : Set Site) (exitEvent_measurable' S p x) (stopEvent_measurable p n S)
  · intro u v huv hu
    apply exitEvent_dependsOnly S x _ _ _ hu
    intro z hz
    simp [occupiedAt, huv z hz]
  · intro u v huv hu
    apply stopSet_insensitive hu
    intro z hz
    simp [occupiedAt, huv z (by simpa using hz)]

private theorem reach_back {q o' : Site → Bool} {n : ℕ} (hq : ∀ z, q z = true → o' z = true)
    {v : Site} (hr : Reach q v) (he : Escapes o' n v) : Escapes o' n (0,0) := by
  induction hr with
  | origin _ => exact he
  | @step u v _ huv hv ih => exact ih (.step huv (hq v hv) he)

/-- Every exterior neighbour of the origin cluster inside the stopping set is closed and
pivotal for escaping. -/
theorem stop_exit_pivotal (p : unitInterval) (n : ℕ) {S : Finset Site} (h0 : (0,0) ∈ S)
    (x : Site) :
    exitEvent S p x ∩ stopEvent p n S ⊆
      {u | closedPivotal (escapeProp n) x (occupiedAt p u)} := by
  rintro u ⟨hx, hS⟩
  change x ∈ exits S (insideCluster S (occupiedAt p u)) at hx
  change stopSet n (occupiedAt p u) = S at hS
  set o := occupiedAt p u
  obtain ⟨hb, hxS⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hb
  have hvS : v ∈ S := insideCluster_subset S o hv
  have hvr := (insideCluster_iff S o v).mp hv
  have escx : Escapes o n x := by
    by_cases hxb : x ∈ ball (n+1)
    · by_contra hne
      exact hxS (hS ▸ mem_stopSet.mpr ⟨hxb, hne⟩)
    · exact .out hxb
  have nescv : ¬ Escapes o n v := (mem_stopSet.mp (hS ▸ hvS)).2
  have closed : o x = false := by
    by_contra hc
    exact nescv (.step hxv (by simpa using hc) escx)
  refine ⟨closed, (mem_stopSet.mp (hS ▸ h0)).2, ?_⟩
  set o' := Function.update o x true
  have hle : ∀ z, o z = true → o' z = true := by
    intro z hz
    by_cases hzx : z = x
    · subst hzx; simp [o']
    · simp [o', hzx, hz]
  have escv : Escapes o' n v := .step hxv (by simp [o']) (escx.mono hle)
  apply reach_back _ hvr escv
  intro z hz
  exact hle z (Bool.and_eq_true_iff.mp hz).2

/-- The pivotal lower bound in the DCT differential inequality. -/
theorem pivotal_sum_lower (p : unitInterval) (n : ℕ)
    (hcost : ∀ S : Finset Site, S ⊆ ball (n+1) → (0,0) ∈ S → 1 ≤ exitCost S (p : ℝ)) :
    1 - escProb p n ≤
      ∑ x ∈ ball (n+2), marks.real {u | closedPivotal (escapeProp n) x (occupiedAt p u)} := by
  classical
  let 𝔖 := (ball (n+1)).powerset.filter fun S ↦ (0,0) ∈ S
  have disj : ∀ (E : Finset Site → Set Ranks), (∀ S, E S ⊆ stopEvent p n S) →
      PairwiseDisjoint (↑𝔖) E := by
    intro E hE S _ T _ hST
    apply Set.disjoint_left.mpr
    intro u h1 h2
    exact hST ((hE S h1).symm.trans (hE T h2))
  -- each pivotal probability dominates the stopping-set decomposition
  have step1 : ∀ x ∈ ball (n+2), ∑ S ∈ 𝔖, marks.real (exitEvent S p x) * marks.real (stopEvent p n S)
      ≤ marks.real {u | closedPivotal (escapeProp n) x (occupiedAt p u)} := by
    intro x _
    calc _ = ∑ S ∈ 𝔖, marks.real (exitEvent S p x ∩ stopEvent p n S) :=
          Finset.sum_congr rfl fun S _ ↦ (stop_exit_indep p n S x).symm
      _ = marks.real (⋃ S ∈ 𝔖, exitEvent S p x ∩ stopEvent p n S) := by
          rw [measureReal_biUnion_finset]
          · exact disj _ (fun S ↦ Set.inter_subset_right)
          · exact fun S _ ↦ (exitEvent_measurable' S p x).inter (stopEvent_measurable p n S)
      _ ≤ _ := by
          apply measureReal_mono _ (measure_ne_top _ _)
          intro u hu
          simp only [mem_iUnion] at hu
          obtain ⟨S, hS, hu⟩ := hu
          exact stop_exit_pivotal p n (Finset.mem_filter.mp hS).2 x hu
  have step2 : ∀ S ∈ 𝔖, 1 ≤ ∑ x ∈ ball (n+2), marks.real (exitEvent S p x) := by
    intro S hS
    obtain ⟨hSb, h0⟩ := Finset.mem_filter.mp hS
    have hSb := Finset.mem_powerset.mp hSb
    calc (1 : ℝ) ≤ exitCost S (p : ℝ) := hcost S hSb h0
      _ = ∑ x ∈ exits S S, marks.real (exitEvent S p x) := exitCost_eq_sum S h0 p
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ measureReal_nonneg)
        intro x hx
        obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
        exact neighbor_mem_ball (hSb hv) he
  have hcover : {u : Ranks | escapeProp n (occupiedAt p u)}ᶜ = ⋃ S ∈ 𝔖, stopEvent p n S := by
    ext u
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, 𝔖, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · intro hne
      refine ⟨stopSet n (occupiedAt p u), ⟨Finset.filter_subset _ _, ?_⟩, rfl⟩
      exact mem_stopSet.mpr ⟨origin_mem_ball _, hne⟩
    · rintro ⟨S, ⟨_, h0⟩, hS⟩
      change stopSet n (occupiedAt p u) = S at hS
      exact (mem_stopSet.mp (hS ▸ h0)).2
  have hmeas : MeasurableSet {u : Ranks | escapeProp n (occupiedAt p u)} :=
    cyl_measurable (escapeProp_dependsOnly n) p
  calc 1 - escProb p n = marks.real {u : Ranks | escapeProp n (occupiedAt p u)}ᶜ :=
        (probReal_compl_eq_one_sub hmeas).symm
    _ = ∑ S ∈ 𝔖, marks.real (stopEvent p n S) := by
        rw [hcover, measureReal_biUnion_finset]
        · exact disj _ (fun S ↦ subset_rfl)
        · exact fun S _ ↦ stopEvent_measurable p n S
    _ ≤ ∑ S ∈ 𝔖, (∑ x ∈ ball (n+2), marks.real (exitEvent S p x)) * marks.real (stopEvent p n S) :=
        Finset.sum_le_sum fun S hS ↦ le_mul_of_one_le_left measureReal_nonneg (step2 S hS)
    _ = ∑ x ∈ ball (n+2), ∑ S ∈ 𝔖, marks.real (exitEvent S p x) * marks.real (stopEvent p n S) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum step1

end SquareSite
