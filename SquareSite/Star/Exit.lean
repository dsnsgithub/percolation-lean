module

public import SquareSite.Star.Cluster
public import SquareSite.Exit.Criterion

/-! Specialization of the local SquareSite finite-cluster argument to the
eight-neighbour matching graph. See the project note for provenance. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology BigOperators unitInterval

namespace SquareSite.Star

theorem BReach.isOpen {o : Site → Bool} {z : Site} (h : BReach o z) : o z = true := by
  cases h <;> assumption

theorem BReach.mono_occupied {o o' : Site → Bool} (h : ∀ z, o z = true → o' z = true)
    {z : Site} (hr : BReach o z) : BReach o' z := by
  induction hr with
  | origin ho => exact .origin (h _ ho)
  | step _ he ho ih => exact .step ih he (h _ ho)

theorem BReach.origin_open {o : Site → Bool} {z : Site} (h : BReach o z) : o (0,0) = true := by
  induction h <;> assumption

theorem insideCluster_iff (d : Finset Site) (o : Site → Bool) (z : Site) :
    z ∈ insideCluster d o ↔ BReach (fun v ↦ decide (v ∈ d) && o v) z := by
  let r := fun v ↦ decide (v ∈ d) && o v
  have hsub : reached r d.card ⊆ d := by
    intro v hv
    have h := (reach_iff_mem_reached.mpr ⟨_, hv⟩).isOpen
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hs : stops r d.card := by
    by_contra hn
    have hg := card_reached_of_not_stops hn
    have hl := Finset.card_le_card hsub
    omega
  exact ⟨fun hz ↦ reach_iff_mem_reached.mpr ⟨_, hz⟩, mem_reached_of_stops hs⟩

private theorem insideCluster_open {d : Finset Site} {o : Site → Bool} {v : Site}
    (hv : v ∈ insideCluster d o) : v ∈ d ∧ o v = true := by
  have h := ((insideCluster_iff d o v).mp hv).isOpen
  simpa using h

theorem actual_rootedAnimal {d : Finset Site} {o : Site → Bool}
    (h0 : (0,0) ∈ d) (ho : o (0,0) = true) : insideCluster d o ∈ rootedAnimals d := by
  let k := insideCluster d o
  have hk {z : Site} : z ∈ k ↔ BReach (fun v ↦ decide (v ∈ d) && o v) z := insideCluster_iff d o z
  have walk {z : Site} (h : BReach (fun v ↦ decide (v ∈ d) && o v) z) :
      BReach (fun v ↦ decide (v ∈ k) && true) z := by
    induction h with
    | origin h => exact .origin (by simp [hk.mpr (BReach.origin h)])
    | step path he h ih => exact .step ih he (by simp [hk.mpr (BReach.step path he h)])
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (fun z h ↦ (insideCluster_open h).1), ?_, ?_⟩
  · exact hk.mpr (.origin (by simp [h0, ho]))
  · apply Finset.Subset.antisymm (fun z h ↦ (insideCluster_open h).1)
    exact fun z h ↦ (insideCluster_iff k _ z).mpr (walk (hk.mp h))

private theorem actual_exposure {d : Finset Site} {o : Site → Bool} {z : Site}
    (hz : z ∈ exposedSites d (insideCluster d o)) :
    o z = decide (z ∈ insideCluster d o) := by
  by_cases hk : z ∈ insideCluster d o
  · simpa [hk] using (insideCluster_open hk).2
  · simp only [exposedSites, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion] at hz
    obtain ⟨⟨v, hv, he⟩, hd⟩ := hz.resolve_left hk
    have hn : o z ≠ true := fun ho ↦ hk ((insideCluster_iff d o z).mpr
      (.step ((insideCluster_iff d o v).mp hv) he (by simp [hd, ho])))
    simpa [hk] using Bool.eq_false_iff.mpr hn

theorem actual_pattern (d : Finset Site) (p : unitInterval) (u : Ranks) :
    u ∈ pattern p (exposedSites d (insideCluster d (occupiedAt p u)))
      (insideCluster d (occupiedAt p u)) := pattern_mem.mpr fun _ h ↦ actual_exposure h

theorem insideCluster_mono (d : Finset Site) {o o' : Site → Bool}
    (h : ∀ z, o z = true → o' z = true) : insideCluster d o ⊆ insideCluster d o' := by
  intro z hz
  apply (insideCluster_iff d o' z).mpr
  apply BReach.mono_occupied _ ((insideCluster_iff d o z).mp hz)
  intro v hv
  obtain ⟨hd, ho⟩ := Bool.and_eq_true_iff.mp hv
  exact Bool.and_eq_true_iff.mpr ⟨hd, h v ho⟩

theorem insideCluster_subset (d : Finset Site) (o : Site → Bool) : insideCluster d o ⊆ d :=
  fun _ hz ↦ (insideCluster_open hz).1

theorem exits_mono (d : Finset Site) {k l : Finset Site} (h : k ⊆ l) : exits d k ⊆ exits d l := by
  intro x hx
  obtain ⟨hb, hd⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.mp hb
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, h hv, he⟩, hd⟩

/-- For a rooted animal, observing its open vertices and closed boundary inside D
determines the whole interior origin cluster. -/
theorem insideCluster_of_pattern {d k : Finset Site} (hk : k ∈ rootedAnimals d)
    {p : unitInterval} {u : Ranks} (hobs : u ∈ pattern p (exposedSites d k) k) :
    insideCluster d (occupiedAt p u) = k := by
  have ha := Finset.mem_filter.mp hk
  have hkd := Finset.mem_powerset.mp ha.1
  have obs := pattern_mem.mp hobs
  apply Finset.Subset.antisymm
  · intro z hz
    rw [insideCluster_iff] at hz
    induction hz with
    | origin _ => exact ha.2.1
    | step _ he ho ih =>
      obtain ⟨hd, hopen⟩ := Bool.and_eq_true_iff.mp ho
      have hf := Finset.mem_union_right k (Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨_, ih, he⟩, of_decide_eq_true hd⟩)
      exact of_decide_eq_true ((obs _ hf).symm.trans hopen)
  · intro z hz
    have hr := (insideCluster_iff k (fun _ ↦ true) z).mp (ha.2.2.symm ▸ hz)
    apply (insideCluster_iff _ _ _).mpr (BReach.mono_occupied _ hr)
    intro v hv
    have hvk : v ∈ k := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
    simp [hkd hvk, obs v (Finset.mem_union_left _ hvk), hvk]

/-- Clusters explored from x use relative coordinates centred at x. -/
def remainder (o : Site → Bool) (f : Finset Site) (x : Site) : Set Site :=
  Set.ofPred (BReach (fun v ↦ decide (x + v ∉ f) && o (x + v)))

private theorem neighbors_sub {v w : Site} (x : Site) (h : w ∈ neighbors v) :
    w - x ∈ neighbors (v - x) := by
  rw [mem_neighbors_iff_adj] at h ⊢
  rcases v with ⟨a,b⟩
  rcases x with ⟨c,d⟩
  rcases w with ⟨e,f⟩
  simp [Comparison.matchingAdjacent, Prod.ext_iff] at *
  omega

/-- On the last departure from the interior cluster, the path enters an exterior
neighbour. Its remaining open sites avoid every site inspected in the domain. -/
theorem reached_after_exit {d : Finset Site} {o : Site → Bool} (h0 : (0,0) ∈ d)
    {z : Site} (hr : BReach o z) :
    let k := insideCluster d o
    z ∈ k ∨ ∃ x ∈ exits d k, z - x ∈ remainder o (exposedSites d k) x := by
  let k := insideCluster d o
  change z ∈ k ∨ ∃ x ∈ exits d k, z - x ∈ remainder o (exposedSites d k) x
  induction hr with
  | origin ho => exact Or.inl ((insideCluster_iff d o _).mpr (.origin (by simp [h0, ho])))
  | @step v w path he ho ih =>
    by_cases hw : w ∈ k
    · exact Or.inl hw
    · have hf : w ∉ exposedSites d k := fun h ↦ hw (by simpa [ho] using actual_exposure h)
      rcases ih with hv | ⟨x, hx, hreach⟩
      · have hb := Finset.mem_biUnion.mpr ⟨v, hv, he⟩
        have hout : w ∉ d := fun hd ↦ hf (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hd⟩))
        refine Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hb, hout⟩, ?_⟩
        change BReach (fun v ↦ decide (w + v ∉ exposedSites d k) && o (w + v)) (w-w)
        rw [sub_self]
        exact .origin (by change (decide (w + 0 ∉ _) && o (w + 0)) = true; simp [hf, ho])
      · refine Or.inr ⟨x, hx, BReach.step hreach (neighbors_sub x he) ?_⟩
        simpa [add_comm x] using And.intro hf ho

theorem infinite_remainder {d : Finset Site} {o : Site → Bool} (h0 : (0,0) ∈ d)
    (h : (Set.ofPred (BReach o)).Infinite) :
    o (0,0) = true ∧ ∃ x ∈ exits d (insideCluster d o),
      (remainder o (exposedSites d (insideCluster d o)) x).Infinite := by
  obtain ⟨y, hy⟩ := h.nonempty
  refine ⟨(show BReach o y from hy).origin_open, ?_⟩
  let k := insideCluster d o
  by_contra! hfin
  apply h
  have fin : (⋃ x ∈ exits d k, (fun v : Site ↦ v + x) '' remainder o (exposedSites d k) x).Finite :=
    (exits d k).finite_toSet.biUnion (fun x hx ↦ (hfin x hx).image _)
  apply (k.finite_toSet.union fin).subset
  intro z hz
  rcases reached_after_exit h0 hz with hz | ⟨x, hx, hr⟩
  · exact Or.inl hz
  · exact Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, z-x, hr, sub_add_cancel z x⟩⟩)

/-- The infinite-cluster density satisfies the finite-domain exit inequality. -/
theorem theta_le_exitCost_mul (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    Comparison.matchingTheta p ≤ exitCost d (p : ℝ) * Comparison.matchingTheta p := by
  let event := fun (k : Finset Site) (x : Site) ↦
    pattern p (exposedSites d k) k ∩ {u : Ranks | (remainder (occupiedAt p u) (exposedSites d k) x).Infinite}
  have cover : percolates p ⊆ ⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x := by
    intro u hu
    obtain ⟨ho, x, hx, hinf⟩ := infinite_remainder hd hu
    simp only [mem_iUnion]
    exact ⟨insideCluster d (occupiedAt p u), actual_rootedAnimal hd ho, x, hx,
      actual_pattern d p u, hinf⟩
  calc
    Comparison.matchingTheta p = marks.real (percolates p) := theta_eq_percolates p
    _ ≤ marks.real (⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x) :=
      measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ rootedAnimals d, marks.real (⋃ x ∈ exits d k, event k x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k, marks.real (event k x) :=
      Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals d, ∑ _x ∈ exits d k, marks.real (pattern p (exposedSites d k) k) * Comparison.matchingTheta p := by
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
      rw [theta_eq_percolates]
      exact pattern_residual_bound p _ k x (fun o ↦ (Set.ofPred (BReach o)).Infinite)
        (fun h hi ↦ hi.mono (fun _ hv ↦ BReach.mono_occupied h hv)) (percolates_measurable p)
    _ = exitCost d (p : ℝ) * Comparison.matchingTheta p := by
      rw [exitCost, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [pattern_mass p (show k ⊆ exposedSites d k from Finset.subset_union_left)]
      simp [mul_assoc]

/-- A strict finite test proves a lower bound on the actual infinite-lattice threshold. -/
theorem finite_exit_criterion (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hcost : exitCost d (p : ℝ) < 1) : Comparison.matchingTheta p = 0 ∧ p ≤ Comparison.matchingCritical := by
  have hz : Comparison.matchingTheta p = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra! hpos
    have hpos' : 0 < Comparison.matchingTheta p := hpos
    exact (theta_le_exitCost_mul d hd p).not_gt (by simpa using mul_lt_mul_of_pos_right hcost hpos')
  refine ⟨hz, le_sInf (fun q hq ↦ ?_)⟩
  by_contra! hqp
  exact (show 0 < Comparison.matchingTheta q from hq).not_ge (hz ▸ theta_mono hqp.le)

def exitEvent (d : Finset Site) (p : unitInterval) (x : Site) : Set Ranks :=
  {u | x ∈ exits d (insideCluster d (occupiedAt p u))}

private theorem exitEvent_decomposition {d : Finset Site} (hd : (0,0) ∈ d)
    (p : unitInterval) (x : Site) :
    exitEvent d p x = ⋃ k ∈ (rootedAnimals d).filter (fun k ↦ x ∈ exits d k),
      pattern p (exposedSites d k) k := by
  ext u
  simp only [mem_iUnion, exitEvent, mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨v, hv, _⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
    have hr := ((insideCluster_iff _ _ _).mp hv).origin_open
    exact ⟨_, Finset.mem_filter.mpr ⟨actual_rootedAnimal hd (Bool.and_eq_true_iff.mp hr).2, hx⟩,
      actual_pattern d p u⟩
  · rintro ⟨k, hk, hu⟩
    rw [insideCluster_of_pattern (Finset.mem_filter.mp hk).1 hu]
    exact (Finset.mem_filter.mp hk).2

/-- The animal polynomial is exactly the sum of the probabilities of individual
exterior sites being adjacent to the origin cluster inside the domain. -/
theorem exitCost_eq_sum (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    exitCost d (p : ℝ) = ∑ x ∈ exits d d, marks.real (exitEvent d p x) := by
  have mass (x : Site) : marks.real (exitEvent d p x) =
      ∑ k ∈ rootedAnimals d, if x ∈ exits d k then
        (p : ℝ)^k.card * (1-p : ℝ)^(exposedSites d k \ k).card else 0 := by
    rw [exitEvent_decomposition hd, measureReal_biUnion_finset]
    · rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ pattern_mass _ Finset.subset_union_left
    · intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro u hua hub
      exact hab ((insideCluster_of_pattern (Finset.mem_filter.mp ha).1 hua).symm.trans
        (insideCluster_of_pattern (Finset.mem_filter.mp hb).1 hub))
    · exact fun k _ ↦ pattern_measurable p _ k
  simp_rw [mass]
  rw [Finset.sum_comm, exitCost]
  apply Finset.sum_congr rfl
  intro k hk
  have hsub := exits_mono d (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  simp

end SquareSite.Star
