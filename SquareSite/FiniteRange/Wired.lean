module

public import SquareSite.FiniteRange.Cluster

/-! Reveal sites inward from the exterior of a finite box. At a terminal state
the sites still hidden have their original product law. Each exit of their origin
cluster is a closed pivotal site for connection to the exterior. -/

public section

open Set

namespace SquareSite.FiniteRange

variable {N : Neighbours}

/-- A path to the exterior of d. Every vertex along the path inside d must be in a.
The first vertex outside d serves as a wired boundary and need not itself be open. -/
inductive Escapes (N : Neighbours) (d a : Finset Site) : Site → Prop
  | outside {z} (hz : z ∉ d) : Escapes N d a z
  | step {z w} (ho : z ∈ a) (he : w ∈ N z) (h : Escapes N d a w) : Escapes N d a z

theorem Escapes.mono {d a b : Finset Site} (hab : a ⊆ b) {z} (h : Escapes N d a z) :
    Escapes N d b z := by
  induction h with
  | outside hz => exact .outside hz
  | step ho he _ ih => exact .step (hab ho) he ih

open Classical in
@[expose] noncomputable def armIndicator (N : Neighbours) (d a : Finset Site) : ℝ :=
  if Escapes N d a (0,0) then 1 else 0

@[expose] noncomputable def armProbability (N : Neighbours) (d : Finset Site) (p : ℝ) : ℝ :=
  maskMean d p (armIndicator N d)

private theorem open_nondecreasing (d a : Finset Site) (z : Site) :
    0 ≤ armIndicator N d (insert z a) - armIndicator N d a := by
  classical
  by_cases h : Escapes N d a (0,0)
  · simp [armIndicator, h, h.mono (Finset.subset_insert z a)]
  · simp [armIndicator, h]; split <;> norm_num

private def onFront (N : Neighbours) (d c : Finset Site) (z : Site) : Prop :=
  ∃ w ∈ N z, w ∉ d ∨ w ∈ c

private theorem onFront_mono {d c c' : Finset Site} (hcc : c ⊆ c') {z}
    (h : onFront N d c z) : onFront N d c' z := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, h.imp_right (fun hx ↦ hcc hx)⟩

private theorem open_front {d c b : Finset Site} {z : Site}
    (hc : ∀ w ∈ c, Escapes N d c w) (hcb : c ⊆ b) (hz : z ∈ b)
    (hf : onFront N d c z) : Escapes N d b z := by
  obtain ⟨w, he, h | h⟩ := hf
  · exact .step hz he (.outside h)
  · exact .step hz he ((hc w h).mono hcb)

private theorem prefix_escape {o : Site → Bool} {z : Site} (hr : Path N o z)
    {d b : Finset Site} (hob : ∀ v, o v = true → v ∈ b) :
    Escapes N d b z → Escapes N d b (0,0) := by
  induction hr with
  | origin _ => exact id
  | @step v w path he _ ih => exact fun h ↦ ih (.step (hob v path.isOpen) he h)

private theorem terminal_escape {d c r a : Finset Site} (hfree : ∀ z ∈ r, ¬ onFront N d c z)
    (har : a ⊆ r) {v} (he : Escapes N d (c ∪ a) v) : v ∉ d ∨ v ∈ c := by
  induction he with
  | outside hv => exact Or.inl hv
  | @step v w ho edge _ ih =>
    exact (Finset.mem_union.mp ho).elim Or.inr
      (fun ha ↦ False.elim (hfree v (har ha) ⟨w, edge, ih⟩))

/-- The frontier of the unexplored region has already been queried. Its vertices
are closed and have a neighbour with a known connection to the exterior. -/
private theorem terminal_exit {d r c a : Finset Site}
    (hc : ∀ z ∈ c, Escapes N d c z) (hfree : ∀ z ∈ r, ¬ onFront N d c z)
    (hb : ∀ z ∈ d, z ∉ r → z ∉ c → onFront N d c z)
    {x} (hx : x ∈ exits N r (inside N r (fun z ↦ decide (z ∈ a)))) :
    x ∈ d ∧ Escapes N d (insert x (c ∪ a)) (0,0) := by
  obtain ⟨hxadj, hxr⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_biUnion.mp hxadj
  have hn := hfree y (inside_subset _ _ hy)
  have hxd : x ∈ d := by_contra fun h ↦ hn ⟨x,hyx,Or.inl h⟩
  have hxc : x ∉ c := fun h ↦ hn ⟨x,hyx,Or.inr h⟩
  have esc := open_front hc (Finset.subset_union_left.trans (Finset.subset_insert x (c ∪ a)))
    (Finset.mem_insert_self ..) (hb x hxd hxr hxc)
  have hr := (inside_iff _ _ _).mp hy
  have inc : ∀ z, (decide (z ∈ r) && decide (z ∈ a)) = true → z ∈ insert x (c ∪ a) :=
    fun z h ↦ Finset.mem_insert_of_mem (Finset.mem_union_right c (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2))
  exact ⟨hxd, prefix_escape hr inc (.step (inc y hr.isOpen) hyx esc)⟩

private theorem terminal_mean {d r c : Finset Site} (hd : (0,0) ∈ d) (p : unitInterval)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ potential N s (p : ℝ))
    (hc : ∀ z ∈ c, Escapes N d c z) (hdis : Disjoint r c)
    (hb : ∀ z ∈ d, z ∉ r → z ∉ c → onFront N d c z)
    (hfree : ∀ z ∈ r, ¬ onFront N d c z) :
    maskMean r p (fun a ↦ 1-armIndicator N d (c ∪ a)) ≤
      maskMean r p (fun a ↦ openingGain d (armIndicator N d) (c ∪ a)) := by
  classical
  by_cases h0 : (0,0) ∈ r
  · have hnot (a : Finset Site) (ha : a ⊆ r) : ¬ Escapes N d (c ∪ a) (0,0) := fun h ↦
      (terminal_escape hfree ha h).elim (· hd) (Finset.disjoint_left.mp hdis h0)
    have const := maskMean_congr (p := (p : ℝ)) (f := fun a ↦ 1-armIndicator N d (c ∪ a))
      (g := fun _ ↦ (1:ℝ)) (fun a (ha : a ⊆ r) ↦ by simp [armIndicator, hnot a ha])
    rw [const, maskMean_const]
    apply (hall r h0).trans
    unfold potential
    apply maskMean_mono
    intro a ha
    let e := exits N r (inside N r (fun z ↦ decide (z ∈ a)))
    have piv (x) (hx : x ∈ e) := terminal_exit hc hfree hb hx
    have one (x) (hx : x ∈ e) :
        armIndicator N d (insert x (c ∪ a))-armIndicator N d (c ∪ a) = 1 := by
      simp [armIndicator, (piv x hx).2, hnot a ha]
    calc
      (e.card : ℝ) = ∑ x ∈ e, (armIndicator N d (insert x (c ∪ a))-armIndicator N d (c ∪ a)) := by
        rw [Finset.sum_congr rfl one]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ (piv x hx).1)
        (fun x _ _ ↦ open_nondecreasing d _ x)
  · apply maskMean_mono
    intro a _
    by_cases h : Escapes N d (c ∪ a) (0,0)
    · simp only [armIndicator, ite_eq_left h, sub_self]
      exact Finset.sum_nonneg (fun x _ ↦ open_nondecreasing d _ x)
    · have hn : (0,0) ∉ c := fun hmem ↦ h ((hc _ hmem).mono Finset.subset_union_left)
      have he := open_front hc (Finset.subset_union_left.trans (Finset.subset_insert (0,0) (c ∪ a)))
        (Finset.mem_insert_self ..) (hb _ hd h0 hn)
      have bound := Finset.single_le_sum (s := d)
        (f := fun z ↦ armIndicator N d (insert z (c ∪ a)) - armIndicator N d (c ∪ a))
        (fun x _ ↦ open_nondecreasing d _ x) hd
      change _ ≤ ∑ z ∈ d, _
      simpa only [armIndicator, ite_eq_left he, ite_eq_right h] using bound

/-- Deferred decisions. Query a site touching the known exterior component until
the remaining region is separated from it by closed sites. -/
private theorem reveal_bound (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ potential N s (p : ℝ))
    (r c : Finset Site) (hc : ∀ z ∈ c, Escapes N d c z) (hdis : Disjoint r c)
    (hb : ∀ z ∈ d, z ∉ r → z ∉ c → onFront N d c z) :
    maskMean r p (fun a ↦ 1-armIndicator N d (c ∪ a)) ≤
      maskMean r p (fun a ↦ openingGain d (armIndicator N d) (c ∪ a)) := by
  classical
  by_cases query : ∃ z ∈ r, onFront N d c z
  · obtain ⟨z, hzr, hf⟩ := query
    have dis := Finset.disjoint_left.mp hdis
    have di : Disjoint (r.erase z) c :=
      Finset.disjoint_left.mpr fun y hy ↦ dis (Finset.mem_erase.mp hy).2
    have closeFront : ∀ x ∈ d, x ∉ r.erase z → x ∉ c → onFront N d c x := by
      intro x hxd hxr hxc
      by_cases hx : x=z
      · simpa [hx] using hf
      · exact hb x hxd (fun h ↦ hxr (Finset.mem_erase.mpr ⟨hx,h⟩)) hxc
    have closed := reveal_bound d hd p hall (r.erase z) c hc di closeFront
    have openEsc : ∀ x ∈ insert z c, Escapes N d (insert z c) x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact open_front hc (Finset.subset_insert _ _) (Finset.mem_insert_self ..) hf
      · exact (hc x h).mono (Finset.subset_insert _ _)
    have openDis : Disjoint (r.erase z) (insert z c) := by
      apply Finset.disjoint_left.mpr
      intro x hx hh
      exact (Finset.mem_insert.mp hh).elim (Finset.mem_erase.mp hx).1 (Finset.disjoint_left.mp di hx)
    have opened := reveal_bound d hd p hall (r.erase z) (insert z c) openEsc openDis
      (fun x hx hxr hxc ↦ onFront_mono (Finset.subset_insert z c)
        (closeFront x hx hxr (fun h ↦ hxc (Finset.mem_insert_of_mem h))))
    have hrem : z ∉ r.erase z := by simp
    rw [← Finset.insert_erase hzr, maskMean_insert hrem, maskMean_insert hrem]
    apply add_le_add (mul_le_mul_of_nonneg_left closed (sub_nonneg.mpr p.2.2))
    apply mul_le_mul_of_nonneg_left _ p.2.1
    simpa only [Finset.union_insert, Finset.insert_union] using opened
  · exact terminal_mean hd p hall hc hdis hb (fun z hz h ↦ query ⟨z,hz,h⟩)
termination_by r.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem hzr

/-- If all finite domains have at least one expected exit, the wired one-arm
probability satisfies the sharpness differential inequality in every box. -/
theorem arm_derivative_bound (N : Neighbours) (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ potential N s (p : ℝ)) :
    1-armProbability N d p ≤ (1-(p : ℝ)) * deriv (armProbability N d) p := by
  have h := reveal_bound d hd p hall d ∅ (by simp) (by simp) (fun x hx hn _ ↦ (hn hx).elim)
  simp only [Finset.empty_union, maskMean_sub, maskMean_const] at h
  obtain ⟨r, hr, he⟩ := maskMean_russo d (armIndicator N d) p
  change _ ≤ (1-(p : ℝ)) * deriv (fun t ↦ maskMean d t (armIndicator N d)) p
  rw [hr.deriv, he]
  exact h

end SquareSite.FiniteRange
