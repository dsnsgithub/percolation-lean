module

public import SquareSite.FiniteRange.Cluster

/-! When the open origin cluster in a domain is known, only its vertices and its
inner boundary have been exposed. Last-exit paths avoid that exposed set. -/

@[expose] public section

open Set MeasureTheory Classical

namespace SquareSite.FiniteRange

variable {N : Neighbours}

noncomputable def animals (N : Neighbours) (d : Finset Site) : Finset (Finset Site) :=
  d.powerset.filter fun k ↦ (0,0) ∈ k ∧ inside N k (fun _ ↦ true) = k

def residual (N : Neighbours) (o : Site → Bool) (f : Finset Site) (x : Site) : Set Site :=
  Set.ofPred (Path N (fun v ↦ decide (x+v ∉ f) && o (x+v)))

private theorem inside_open {d : Finset Site} {o : Site → Bool} {v : Site}
    (hv : v ∈ inside N d o) : v ∈ d ∧ o v = true := by
  have h := ((inside_iff d o v).mp hv).isOpen
  simpa using h

theorem actual_rootedAnimal {d : Finset Site} {o : Site → Bool}
    (h0 : (0,0) ∈ d) (ho : o (0,0) = true) : inside N d o ∈ animals N d := by
  let k := inside N d o
  have hk {z : Site} : z ∈ k ↔ Path N (fun v ↦ decide (v ∈ d) && o v) z := inside_iff d o z
  have walk {z : Site} (h : Path N (fun v ↦ decide (v ∈ d) && o v) z) :
      Path N (fun v ↦ decide (v ∈ k) && true) z := by
    induction h with
    | origin h => exact .origin (by simp [hk.mpr (Path.origin h)])
    | step path he h ih => exact .step ih he (by simp [hk.mpr (Path.step path he h)])
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (fun z h ↦ (inside_open h).1), ?_, ?_⟩
  · exact hk.mpr (.origin (by simp [h0, ho]))
  · apply Finset.Subset.antisymm (fun z h ↦ (inside_open h).1)
    exact fun z h ↦ (inside_iff k _ z).mpr (walk (hk.mp h))

private theorem actual_exposure {d : Finset Site} {o : Site → Bool} {z : Site}
    (hz : z ∈ exposed N d (inside N d o)) :
    o z = decide (z ∈ inside N d o) := by
  by_cases hk : z ∈ inside N d o
  · simpa [hk] using (inside_open hk).2
  · simp only [exposed, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion] at hz
    obtain ⟨⟨v, hv, he⟩, hd⟩ := hz.resolve_left hk
    have hn : o z ≠ true := fun ho ↦ hk ((inside_iff d o z).mpr
      (.step ((inside_iff d o v).mp hv) he (by simp [hd, ho])))
    simpa [hk] using Bool.eq_false_iff.mpr hn

theorem actual_pattern (d : Finset Site) (p : unitInterval) (u : Ranks) :
    u ∈ pattern p (exposed N d (inside N d (occupiedAt p u)))
      (inside N d (occupiedAt p u)) := pattern_mem.mpr fun _ h ↦ actual_exposure h

/-- For a rooted animal, observing its open vertices and closed boundary inside D
determines the whole interior origin cluster. -/
theorem inside_of_pattern {d k : Finset Site} (hk : k ∈ animals N d)
    {p : unitInterval} {u : Ranks} (hobs : u ∈ pattern p (exposed N d k) k) :
    inside N d (occupiedAt p u) = k := by
  have ha := Finset.mem_filter.mp hk
  have hkd := Finset.mem_powerset.mp ha.1
  have obs := pattern_mem.mp hobs
  apply Finset.Subset.antisymm
  · intro z hz
    rw [inside_iff] at hz
    induction hz with
    | origin _ => exact ha.2.1
    | step _ he ho ih =>
      obtain ⟨hd, hopen⟩ := Bool.and_eq_true_iff.mp ho
      have hf := Finset.mem_union_right k (Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨_, ih, he⟩, of_decide_eq_true hd⟩)
      exact of_decide_eq_true ((obs _ hf).symm.trans hopen)
  · intro z hz
    have hr := (inside_iff k (fun _ ↦ true) z).mp (ha.2.2.symm ▸ hz)
    apply (inside_iff _ _ _).mpr (Path.mono _ hr)
    intro v hv
    have hvk : v ∈ k := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
    simp [hkd hvk, obs v (Finset.mem_union_left _ hvk), hvk]

/-- On the last departure from the interior cluster, the path enters an exterior
neighbour. Its remaining open sites avoid every site inspected in the domain. -/
theorem reached_after_exit (shift : ∀ t {v w}, w ∈ N v → w-t ∈ N (v-t)) {d : Finset Site} {o : Site → Bool} (h0 : (0,0) ∈ d)
    {z : Site} (hr : Path N o z) :
    let k := inside N d o
    z ∈ k ∨ ∃ x ∈ exits N d k, z - x ∈ residual N o (exposed N d k) x := by
  let k := inside N d o
  change z ∈ k ∨ ∃ x ∈ exits N d k, z - x ∈ residual N o (exposed N d k) x
  induction hr with
  | origin ho => exact Or.inl ((inside_iff d o _).mpr (.origin (by simp [h0, ho])))
  | @step v w path he ho ih =>
    by_cases hw : w ∈ k
    · exact Or.inl hw
    · have hf : w ∉ exposed N d k := fun h ↦ hw (by simpa [ho] using actual_exposure h)
      rcases ih with hv | ⟨x, hx, hreach⟩
      · have hb := Finset.mem_biUnion.mpr ⟨v, hv, he⟩
        have hout : w ∉ d := fun hd ↦ hf (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hd⟩))
        refine Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hb, hout⟩, ?_⟩
        change Path N (fun v ↦ decide (w + v ∉ exposed N d k) && o (w + v)) (w-w)
        rw [sub_self]
        exact .origin (by change (decide (w + 0 ∉ _) && o (w + 0)) = true; simp [hf, ho])
      · refine Or.inr ⟨x, hx, Path.step hreach (shift x he) ?_⟩
        simpa [add_comm x] using And.intro hf ho

private theorem exitEvent_decomposition {d : Finset Site} (hd : (0,0) ∈ d)
    (p : unitInterval) (x : Site) :
    {u | x ∈ exits N d (inside N d (occupiedAt p u))} = ⋃ k ∈ (animals N d).filter (fun k ↦ x ∈ exits N d k),
      pattern p (exposed N d k) k := by
  ext u
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨v, hv, _⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
    have hr := ((inside_iff _ _ _).mp hv).origin_open
    exact ⟨_, Finset.mem_filter.mpr ⟨actual_rootedAnimal hd (Bool.and_eq_true_iff.mp hr).2, hx⟩,
      actual_pattern d p u⟩
  · rintro ⟨k, hk, hu⟩
    rw [inside_of_pattern (Finset.mem_filter.mp hk).1 hu]
    exact (Finset.mem_filter.mp hk).2

/-- The expected exit count is a finite sum over explored clusters. -/
theorem potential_by_clusters (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    potential N d p = ∑ k ∈ animals N d, (exits N d k).card * marks.real (pattern p (exposed N d k) k) := by
  have mass (x : Site) : marks.real ({u | x ∈ exits N d (inside N d (occupiedAt p u))}) =
      ∑ k ∈ animals N d, if x ∈ exits N d k then
        (p : ℝ)^k.card * (1-p : ℝ)^(exposed N d k \ k).card else 0 := by
    rw [exitEvent_decomposition hd, measureReal_biUnion_finset]
    · rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ pattern_mass _ Finset.subset_union_left
    · intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro u hua hub
      exact hab ((inside_of_pattern (Finset.mem_filter.mp ha).1 hua).symm.trans
        (inside_of_pattern (Finset.mem_filter.mp hb).1 hub))
    · exact fun k _ ↦ pattern_measurable p _ k
  rw [potential_eq_sum]
  simp_rw [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have sub : exits N d k ⊆ exits N d d := exits_mono (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub,
    pattern_mass p (show k ⊆ exposed N d k from Finset.subset_union_left)]
  simp

end SquareSite.FiniteRange
