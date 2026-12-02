module

public import SquareSite.Lower.ExplorationModel

public section

namespace SquareSite.Exploration

open Finset

private theorem neighbors_eq (z : Site) :
    neighbors z = (allDirs.map (z + ·)).toFinset := by
  rcases z with ⟨a, b⟩
  ext w
  simp [neighbors, allDirs, Prod.ext_iff]
  omega

private theorem mem_unitDirs {d : Site} : d ∈ unitDirs ↔ d = (1,0) ∨ d = (0,1) ∨ d = (-1,0) ∨ d = (0,-1) := by
  simp [unitDirs]

/-- Every neighbour of the expanded column is assigned after its expansion. -/
theorem neighbors_subset_after (A : Finset Site) (e : Entry) (_he : e.dir ∈ unitDirs) :
    neighbors e.pos ⊆ A ∪ ((slotDirs A e).map (e.pos + ·)).toFinset := by
  intro z hz
  rw [neighbors_eq] at hz
  simp only [List.mem_toFinset, List.mem_map] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  by_cases hA : e.pos + d ∈ A
  · exact mem_union_left _ hA
  · apply mem_union_right
    simp only [List.mem_toFinset, List.mem_map, slotDirs, List.mem_append, freeDirs,
      List.mem_filter, majorityDirs, minorityDirs]
    refine ⟨d, ?_, rfl⟩
    by_cases hp : positive d = positive e.dir
    · left; exact ⟨⟨hd, by simp [hp]⟩, by simpa using hA⟩
    · right; exact ⟨⟨hd, by simp [hp]⟩, by simpa using hA⟩

private theorem dir_mem_of_slot {A : Finset Site} {e : Entry} {d : Site} (h : d ∈ slotDirs A e) :
    d ∈ unitDirs := by
  simp only [slotDirs, List.mem_append, freeDirs, List.mem_filter, majorityDirs,
    minorityDirs] at h
  have : d ∈ allDirs := by rcases h with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  simpa [allDirs, unitDirs] using this

theorem inv_step {s : State} (hs : Inv s) (y : Finset ℕ) : Inv (step s y) := by
  unfold step
  split
  · exact hs
  · rename_i e rest hst
    have he := hs e (by simp [hst])
    intro f hf
    simp only [List.mem_append] at hf
    set A' := s.assigned ∪ ((slotDirs s.assigned e).map (e.pos + ·)).toFinset
    have hsub : s.assigned ⊆ A' := subset_union_left
    have hnb : neighbors e.pos ⊆ A' := neighbors_subset_after _ e he.1
    rcases hf with hf | hf
    · simp only [pushed, List.mem_map, List.mem_filter] at hf
      obtain ⟨⟨d, i⟩, ⟨hdi, -⟩, rfl⟩ := hf
      have hd : d ∈ slotDirs s.assigned e := List.fst_mem_of_mem_zipIdx hdi
      have hpos : e.pos + d - d = e.pos := by abel
      refine ⟨dir_mem_of_slot hd, ?_, ?_, ?_⟩
      · rw [hpos]
        apply hsub
        apply he.2.2.1
        rcases e with ⟨⟨a,b⟩, ⟨c,c'⟩, _⟩
        rcases mem_unitDirs.mp he.1 with h | h | h | h <;>
          simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
          simp [neighbors]
      · rw [hpos]; exact hnb
      · intro dx hdx
        simp only [Option.some.injEq] at hdx
        subst hdx
        refine ⟨he.1, ?_⟩
        rw [hpos]
        exact he.2.2.1.trans hsub
    · have hf' := hs f (by simp [hst, hf])
      exact ⟨hf'.1, hsub hf'.2.1, hf'.2.2.1.trans hsub,
        fun dx h ↦ ⟨(hf'.2.2.2 dx h).1, (hf'.2.2.2 dx h).2.trans hsub⟩⟩

theorem inv_root (y : Finset ℕ) : Inv (rootState y) := by
  intro f hf
  simp only [rootState, List.mem_map, List.mem_filter] at hf
  obtain ⟨⟨d, i⟩, ⟨hdi, -⟩, rfl⟩ := hf
  have hd : d ∈ allDirs := List.fst_mem_of_mem_zipIdx hdi
  have hpos : (0,0) + d - d = ((0,0) : Site) := by abel
  refine ⟨by simpa [allDirs, unitDirs] using hd, ?_, ?_, ?_⟩
  · rw [hpos]; exact mem_insert_self _ _
  · rw [hpos, neighbors_eq]; exact subset_insert _ _
  · intro dx h; simp at h

theorem inv_run {s : State} (hs : Inv s) (records : List (Finset ℕ)) : Inv (run s records) := by
  induction records generalizing s with
  | nil => exact hs
  | cons y ys ih => exact ih (inv_step hs y)

private theorem free_two_le_one (A : Finset Site) (x : Site) {a b : Site}
    (h : x + a ∈ A ∨ x + b ∈ A) : (freeDirs A x [a, b]).length ≤ 1 := by
  unfold freeDirs
  rcases h with h | h <;> by_cases h' : x + a ∈ A <;> by_cases h'' : x + b ∈ A <;>
    simp_all

theorem majorityDirs_pos {d : Site} (h : positive d = true) : majorityDirs d = [(1,0), (0,1)] := by
  rw [majorityDirs, h]; decide

theorem majorityDirs_neg {d : Site} (h : positive d = false) :
    majorityDirs d = [(-1,0), (0,-1)] := by
  rw [majorityDirs, h]; decide

theorem minorityDirs_pos {d : Site} (h : positive d = true) :
    minorityDirs d = [(-1,0), (0,-1)] := by
  rw [minorityDirs, h]; decide

theorem minorityDirs_neg {d : Site} (h : positive d = false) : minorityDirs d = [(1,0), (0,1)] := by
  rw [minorityDirs, h]; decide

/-- The parent direction is a minority direction and the parent is assigned, so a batch has
at most one minority slot. -/
theorem minority_le_one {s : State} (hs : Inv s) {e : Entry} {rest : List Entry}
    (hst : s.stack = e :: rest) :
    (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≤ 1 := by
  obtain ⟨hd, hpar, -, -⟩ := hs e (by simp [hst])
  rcases e with ⟨⟨a,b⟩, d, _⟩
  simp only at hd hpar ⊢
  rcases mem_unitDirs.mp hd with h | h | h | h <;> subst h
  · rw [minorityDirs_pos (by decide)]
    exact free_two_le_one _ _ (Or.inl (by convert hpar using 1; ext <;> simp [sub_eq_add_neg]))
  · rw [minorityDirs_pos (by decide)]
    exact free_two_le_one _ _ (Or.inr (by convert hpar using 1; ext <;> simp [sub_eq_add_neg]))
  · rw [minorityDirs_neg (by decide)]
    exact free_two_le_one _ _ (Or.inl (by convert hpar using 1; ext <;> simp))
  · rw [minorityDirs_neg (by decide)]
    exact free_two_le_one _ _ (Or.inr (by convert hpar using 1; ext <;> simp))

/-- **Missing neighbour.** A minority child (incoming orientation different from its parent's)
has at most one free majority slot: one of its majority neighbours is a neighbour of its
grandparent, assigned when the grandparent expanded. -/
theorem missing_neighbour {s : State} (hs : Inv s) {e : Entry} {rest : List Entry}
    (hst : s.stack = e :: rest) {dx : Site} (hdx : e.parentDir = some dx)
    (horient : positive e.dir ≠ positive dx) :
    (freeDirs s.assigned e.pos (majorityDirs e.dir)).length ≤ 1 := by
  obtain ⟨hd, -, -, hg⟩ := hs e (by simp [hst])
  obtain ⟨hdx', hgn⟩ := hg dx hdx
  rcases e with ⟨⟨a,b⟩, d, _⟩
  simp only at hd hgn horient ⊢
  rcases mem_unitDirs.mp hd with h | h | h | h <;> subst h <;>
    rcases mem_unitDirs.mp hdx' with h' | h' | h' | h' <;> subst h' <;>
    simp [positive] at horient <;>
    first
      | rw [majorityDirs_pos (by decide)]
      | rw [majorityDirs_neg (by decide)]
  all_goals
    apply free_two_le_one
    first
      | (left; apply hgn; by_contra hn; revert hn;
          simp only [neighbors, mem_insert, mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, not_or]; omega)
      | (right; apply hgn; by_contra hn; revert hn;
          simp only [neighbors, mem_insert, mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, not_or]; omega)

/-- Contrapositive form used on page 2: a column with two free majority slots is a child of
the root or a majority child. -/
theorem two_majority_slots {s : State} (hs : Inv s) {e : Entry} {rest : List Entry}
    (hst : s.stack = e :: rest)
    (h2 : 2 ≤ (freeDirs s.assigned e.pos (majorityDirs e.dir)).length) :
    e.parentDir = none ∨ ∃ dx, e.parentDir = some dx ∧ positive e.dir = positive dx := by
  rcases hp : e.parentDir with _ | dx
  · exact Or.inl rfl
  · right
    refine ⟨dx, rfl, ?_⟩
    by_contra ho
    have := missing_neighbour hs hst hp ho
    omega

/-- A batch never contains an assigned column. -/
theorem batch_fresh (A : Finset Site) (e : Entry) :
    ∀ d ∈ slotDirs A e, e.pos + d ∉ A := by
  intro d hd
  simp only [slotDirs, List.mem_append, freeDirs, List.mem_filter, decide_eq_true_eq] at hd
  rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h

end SquareSite.Exploration
