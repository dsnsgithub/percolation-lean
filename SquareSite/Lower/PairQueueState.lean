module

public import SquareSite.Core.Base
public import SquareSite.Lower.PairBatchKernel
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Public exploration state and geometric slot bounds for the 3-type `(F, L, P)` queue

Extends `QueueState` so the FIFO queue holds either a single successful column (`F` or `L`)
or a correlated pair `pair s₁ s₂ dir` of two simultaneously succeeding majority children
`(maj1 p dir, maj2 p dir)` of an already-expanded parent `p`. -/

@[expose] public section

namespace SquareSite.Comparison.PairType

/-- A queued item: either a single column (`F` or `L`) or a correlated majority sibling pair. -/
inductive QEntry where
  | single (site : Site) (dir : Bool) (typ : SlotType)
  | pair (s₁ s₂ : Site) (dir : Bool)
  deriving DecidableEq, Repr

/-- Retained mark(s) aligned with a `QEntry`. -/
inductive QMark where
  | single (m : Mark)
  | pair (m₁ m₂ : Mark)
  deriving DecidableEq, Repr

/-- The site(s) contained in a `QEntry`. -/
def QEntry.sites : QEntry → List Site
  | .single s _ _ => [s]
  | .pair s₁ s₂ _ => [s₁, s₂]

/-- All sites contained in a queue of `QEntry`s. -/
def queueSites (q : List QEntry) : List Site :=
  q.flatMap QEntry.sites

/-- Type alignment between a `QEntry` and its retained `QMark`. -/
def QMarkMatch : QEntry → QMark → Prop
  | .single _ _ _, .single _ => True
  | .pair _ _ _, .pair _ _ => True
  | _, _ => False

/-- Public state of the 3-type queue exploration. -/
structure PubState where
  assigned : Finset Site
  successes : Finset Site
  expanded : Finset Site
  queue : List QEntry
  deriving DecidableEq

/-- Full state atom of the coupled exploration. -/
structure Atom where
  st : PubState
  η : Finset LayerSite
  marks : List QMark

/-- The non-root box of radius `n + 1`: `ball (n + 1) \ {(0, 0)}`. -/
def boxR (n : ℕ) : Finset Site := ball (n + 1) \ {(0, 0)}

/-- The layer sites above `boxR n`. -/
def layerBoxR (n : ℕ) : Finset LayerSite := (boxR n) ×ˢ Finset.univ

theorem not_origin_mem_boxR (n : ℕ) : (0, 0) ∉ boxR n := by
  simp [boxR]

theorem origin_mem_ball (k : ℕ) : (0, 0) ∈ ball k := by
  induction k with
  | zero => simp [ball, reached]
  | succ k ih =>
    simp only [ball, reached, Finset.mem_union]
    exact Or.inl ih

theorem ball_mono {k m : ℕ} (h : k ≤ m) : ball k ⊆ ball m := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    intro z hz
    simp only [ball, reached, Finset.mem_union]
    exact Or.inl (ih hz)

theorem neighbors_subset_ball_succ {k : ℕ} {x : Site} (hx : x ∈ ball k) :
    neighbors x ⊆ ball (k + 1) := by
  intro y hy
  simp only [ball, reached, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, and_true]
  exact Or.inr ⟨x, hx, hy⟩

/-- Unassigned majority neighbors of `(x, dir)` given `assigned`. -/
def majSlots (assigned : Finset Site) (x : Site) (dir : Bool) : List Site :=
  [maj1 x dir, maj2 x dir].filter (fun y ↦ decide (y ∉ assigned))

/-- Unassigned minority neighbors of `(x, dir)` given `assigned`. -/
def minSlots (assigned : Finset Site) (x : Site) (dir : Bool) : List Site :=
  [min1 x dir, min2 x dir].filter (fun y ↦ decide (y ∉ assigned))

theorem majSlots_length_le_two (assigned : Finset Site) (x : Site) (dir : Bool) :
    (majSlots assigned x dir).length ≤ 2 := by
  unfold majSlots
  exact (List.length_filter_le _ _).trans (by simp)

theorem majSlots_length_le_one_of_mem {assigned : Finset Site} {x : Site} {dir : Bool}
    (h : maj1 x dir ∈ assigned ∨ maj2 x dir ∈ assigned) :
    (majSlots assigned x dir).length ≤ 1 := by
  unfold majSlots
  rcases h with h1 | h2
  · by_cases h2 : maj2 x dir ∈ assigned <;> simp [h1, h2]
  · by_cases h1 : maj1 x dir ∈ assigned <;> simp [h1, h2]

theorem minSlots_length_le_one_of_mem {assigned : Finset Site} {x : Site} {dir : Bool}
    (h : min1 x dir ∈ assigned ∨ min2 x dir ∈ assigned) :
    (minSlots assigned x dir).length ≤ 1 := by
  unfold minSlots
  rcases h with h1 | h2
  · by_cases h2 : min2 x dir ∈ assigned <;> simp [h1, h2]
  · by_cases h1 : min1 x dir ∈ assigned <;> simp [h1, h2]

/-- Incoming parent step check: `p` is one of `min1 x dir` or `min2 x dir`. -/
def isParentOf (p x : Site) (dir : Bool) : Prop :=
  p = min1 x dir ∨ p = min2 x dir

theorem isParentOf_maj1 (x : Site) (dir : Bool) : isParentOf x (maj1 x dir) dir := by
  left; cases dir <;> simp [maj1, min1]

theorem isParentOf_maj2 (x : Site) (dir : Bool) : isParentOf x (maj2 x dir) dir := by
  right; cases dir <;> simp [maj2, min2]

theorem isParentOf_min1 (x : Site) (dir : Bool) : isParentOf x (min1 x dir) (!dir) := by
  left; cases dir <;> simp [min1]

theorem isParentOf_min2 (x : Site) (dir : Bool) : isParentOf x (min2 x dir) (!dir) := by
  right; cases dir <;> simp [min2]

/-- Lemma 1 (minority claim): every unassigned minority child of `x` already has a majority
neighbor in `assigned`. -/
theorem lemma1_minority {assigned : Finset Site} {p x y : Site} {dir : Bool}
    (hp_nbr : neighbors p ⊆ assigned)
    (hp_parent : isParentOf p x dir)
    (hy_min : y = min1 x dir ∨ y = min2 x dir)
    (hy_fresh : y ∉ assigned)
    (hp_ass : p ∈ assigned) :
    maj1 y (!dir) ∈ assigned ∨ maj2 y (!dir) ∈ assigned := by
  have hne : y ≠ p := fun h ↦ hy_fresh (h ▸ hp_ass)
  cases dir
  · rcases hp_parent with rfl | rfl <;> rcases hy_min with rfl | rfl
    · exact absurd rfl hne
    · left; apply hp_nbr; simp [maj1, min1, min2, neighbors]
    · right; apply hp_nbr; simp [maj2, min1, min2, neighbors]
    · exact absurd rfl hne
  · rcases hp_parent with rfl | rfl <;> rcases hy_min with rfl | rfl
    · exact absurd rfl hne
    · left; apply hp_nbr; simp [maj1, min1, min2, neighbors]
    · right; apply hp_nbr; simp [maj2, min1, min2, neighbors]
    · exact absurd rfl hne

/-- Geometric identities for a correlated pair `(s₁, s₂) = (maj1 p dir, maj2 p dir)`. -/
theorem pair_geom (p : Site) (dir : Bool) :
    let s₁ := maj1 p dir
    let s₂ := maj2 p dir
    let v₁ := maj1 s₁ dir
    let u  := maj2 s₁ dir
    let v₂ := maj2 s₂ dir
    let w₁ := min2 s₁ dir
    let w₂ := min1 s₂ dir
    u = maj1 s₂ dir ∧
    min1 s₁ dir = p ∧
    min2 s₂ dir = p ∧
    maj2 v₁ dir ∈ neighbors u ∧
    maj1 v₂ dir ∈ neighbors u ∧
    maj1 w₁ (!dir) ∈ neighbors p ∧
    maj2 w₂ (!dir) ∈ neighbors p ∧
    ([v₁, u, v₂, w₁, w₂] : List Site).Nodup := by
  cases dir <;>
    refine ⟨by simp [maj1, maj2],
            by simp [maj1, min1],
            by simp [maj2, min2],
            by simp [maj1, maj2, neighbors],
            by simp [maj1, maj2, neighbors],
            by simp [maj1, min2, neighbors],
            by simp [maj2, min1, neighbors],
            by simp [maj1, maj2, min1, min2, Prod.ext_iff]; omega⟩

/-- The union of neighbors of a `QEntry`. -/
def entryNeighbors : QEntry → Finset Site
  | .single s _ _ => neighbors s
  | .pair s₁ s₂ _ => neighbors s₁ ∪ neighbors s₂

/-- Queue slot-bound invariant: for every `.single s dir .L` item at index `i`, either one of
its majority neighbors is already in `assigned`, OR there is an earlier entry `q[j]` (`j < i`)
such that one of its majority neighbors lies in `entryNeighbors q[j]`. -/
def QueueSlotInv (assigned : Finset Site) (q : List QEntry) : Prop :=
  ∀ (i : ℕ) (hi : i < q.length) (s : Site) (dir : Bool),
    q[i] = .single s dir .L →
    (maj1 s dir ∈ assigned ∨ maj2 s dir ∈ assigned) ∨
    ∃ (j : ℕ) (hj : j < i),
      maj1 s dir ∈ entryNeighbors q[j] ∨
      maj2 s dir ∈ entryNeighbors q[j]

theorem head_majSlots_le_one {assigned : Finset Site} {s : Site} {dir : Bool} {rest : List QEntry}
    (hinv : QueueSlotInv assigned (.single s dir .L :: rest)) :
    (majSlots assigned s dir).length ≤ 1 := by
  have h0 := hinv 0 (by simp) s dir rfl
  rcases h0 with hass | ⟨j, hj, _⟩
  · exact majSlots_length_le_one_of_mem hass
  · omega

theorem queueSlotInv_step {assigned : Finset Site} {hd : QEntry} {rest newItems : List QEntry}
    (hinv : QueueSlotInv assigned (hd :: rest))
    (hnew : ∀ (i : ℕ) (hi : i < newItems.length) (s : Site) (dir : Bool),
      newItems[i] = .single s dir .L →
      (maj1 s dir ∈ assigned ∪ entryNeighbors hd ∨
       maj2 s dir ∈ assigned ∪ entryNeighbors hd) ∨
      ∃ (j : ℕ) (hj : j < i),
        maj1 s dir ∈ entryNeighbors newItems[j] ∨
        maj2 s dir ∈ entryNeighbors newItems[j]) :
    QueueSlotInv (assigned ∪ entryNeighbors hd) (rest ++ newItems) := by
  intro i hi s dir hL
  by_cases hlt : i < rest.length
  · have hget : (rest ++ newItems)[i] = rest[i] := List.getElem_append_left hlt
    rw [hget] at hL
    have hprev := hinv (i + 1) (by simp; omega) s dir (by simpa using hL)
    rcases hprev with (h1 | h2) | ⟨j, hj, hnbr⟩
    · left; left; exact Finset.mem_union_left _ h1
    · left; right; exact Finset.mem_union_left _ h2
    · cases j with
      | zero =>
        left
        rcases hnbr with h1 | h2
        · left; exact Finset.mem_union_right _ h1
        · right; exact Finset.mem_union_right _ h2
      | succ j' =>
        right
        refine ⟨j', by omega, ?_⟩
        have hgetj : (rest ++ newItems)[j']'(by simp; omega) = rest[j'] :=
          List.getElem_append_left (by omega)
        simpa [hgetj] using hnbr
  · have hge : rest.length ≤ i := Nat.le_of_not_lt hlt
    have hi' : i - rest.length < newItems.length := by simp at hi; omega
    have hget : (rest ++ newItems)[i] = newItems[i - rest.length] :=
      List.getElem_append_right hge
    rw [hget] at hL
    rcases hnew (i - rest.length) hi' s dir hL with hass | ⟨j, hj, hnbr⟩
    · exact Or.inl hass
    · right
      refine ⟨rest.length + j, by omega, ?_⟩
      have hgetj : (rest ++ newItems)[rest.length + j]'(by simp; omega) = newItems[j] := by
        rw [List.getElem_append_right (by omega)]
        simp
      simpa [hgetj] using hnbr

/-- Structural parent invariant for a `QEntry` relative to `expanded`. -/
def EntryParentInv (expanded : Finset Site) : QEntry → Prop
  | .single s dir _ => ∃ p ∈ expanded, isParentOf p s dir
  | .pair s₁ s₂ dir => ∃ p ∈ expanded, s₁ = maj1 p dir ∧ s₂ = maj2 p dir

/-- Complete geometric and structural invariant for a public state after `k` steps (`k ≤ n`). -/
structure ValidPub (n k : ℕ) (st : PubState) : Prop where
  hk : k ≤ n
  origin_expanded : (0, 0) ∈ st.expanded
  expanded_sub_succ : st.expanded ⊆ st.successes
  succ_sub_ass : st.successes ⊆ st.assigned
  ass_sub_ball : st.assigned ⊆ ball (k + 1)
  expanded_nbrs : ∀ z ∈ st.expanded, neighbors z ⊆ st.assigned
  queue_nodup : (queueSites st.queue).Nodup
  queue_disj_expanded : ∀ z ∈ queueSites st.queue, z ∉ st.expanded
  queue_sub_succ : ∀ z ∈ queueSites st.queue, z ∈ st.successes
  succ_eq_union : ∀ z ∈ st.successes, z ∈ st.expanded ∨ z ∈ queueSites st.queue
  queue_parent : ∀ e ∈ st.queue, EntryParentInv st.expanded e
  queue_slot : QueueSlotInv st.assigned st.queue
  expanded_card_or_empty : st.queue = [] ∨ k + 1 ≤ st.expanded.card

/-- Non-root assigned sites of a public state. -/
def assignedNonRoot (st : PubState) : Finset Site := st.assigned \ {(0, 0)}

/-- Layer sites above `assignedNonRoot st`. -/
def assignedLayer (st : PubState) : Finset LayerSite := (assignedNonRoot st) ×ˢ Finset.univ

/-- Insert the two open root column sites `((0,0), 0)` and `((0,0), 1)` into a layer set. -/
def insertRoot (η : Finset LayerSite) : Finset LayerSite :=
  insert ((0, 0), 0) (insert ((0, 0), 1) η)

theorem assignedNonRoot_sub_boxR {n k : ℕ} {st : PubState} (hv : ValidPub n k st) :
    assignedNonRoot st ⊆ boxR n := by
  intro z hz
  simp only [assignedNonRoot, boxR, Finset.mem_sdiff, Finset.mem_singleton] at hz ⊢
  exact ⟨ball_mono (Nat.add_le_add_right hv.hk 1) (hv.ass_sub_ball hz.1), hz.2⟩

theorem assignedLayer_sub_layerBoxR {n k : ℕ} {st : PubState} (hv : ValidPub n k st) :
    assignedLayer st ⊆ layerBoxR n := by
  intro v hv'
  simp only [assignedLayer, layerBoxR, Finset.mem_product, Finset.mem_univ, and_true] at hv' ⊢
  exact assignedNonRoot_sub_boxR hv hv'

/-- Physical reachability of the retained mark(s) for a `(QEntry, QMark)` pair. -/
def EntryReach (η : Finset LayerSite) : QEntry → QMark → Prop
  | .single s dir _, .single m =>
    ∀ j : Fin 2, hasLayer dir m.toMark0 j = true →
      openPath layerAdjacent (fun v ↦ v ∈ insertRoot η) ((0, 0), 0) (s, j)
  | .pair s₁ s₂ dir, .pair m₁ m₂ =>
    (∀ j : Fin 2, hasLayer dir m₁.toMark0 j = true →
      openPath layerAdjacent (fun v ↦ v ∈ insertRoot η) ((0, 0), 0) (s₁, j)) ∧
    (∀ j : Fin 2, hasLayer dir m₂.toMark0 j = true →
      openPath layerAdjacent (fun v ↦ v ∈ insertRoot η) ((0, 0), 0) (s₂, j))
  | _, _ => False

/-- Full validity invariant for a coupled state atom `(st, η, marks)` at step `k ≤ n`. -/
structure ValidAtom (n k : ℕ) (a : Atom) : Prop where
  pub : ValidPub n k a.st
  marks_len : a.marks.length = a.st.queue.length
  η_sub : a.η ⊆ assignedLayer a.st
  expanded_reach : ∀ z ∈ a.st.expanded,
    ∃ j : Fin 2, openPath layerAdjacent (fun v ↦ v ∈ insertRoot a.η) ((0, 0), 0) (z, j)
  queue_reach : ∀ (i : ℕ) (hi : i < a.st.queue.length) (hm : i < a.marks.length),
    EntryReach a.η a.st.queue[i] a.marks[i]

theorem openPath_mono {V : Type*} {edge : V → V → Prop} {occ₁ occ₂ : V → Prop} {x z : V}
    (hsub : ∀ v, occ₁ v → occ₂ v) (hp : openPath edge occ₁ x z) : openPath edge occ₂ x z := by
  rcases hp with ⟨hx, hpath⟩
  refine ⟨hsub x hx, ?_⟩
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1, hsub _ hstep.2⟩

theorem entryReach_mono {η₁ η₂ : Finset LayerSite} (hsub : ∀ v, v ∈ insertRoot η₁ → v ∈ insertRoot η₂)
    {e : QEntry} {m : QMark} (hr : EntryReach η₁ e m) : EntryReach η₂ e m := by
  cases e <;> cases m
  · intro j hj; exact openPath_mono hsub (hr j hj)
  · exact False.elim hr
  · exact False.elim hr
  · exact ⟨fun j hj ↦ openPath_mono hsub (hr.1 j hj), fun j hj ↦ openPath_mono hsub (hr.2 j hj)⟩

end SquareSite.Comparison.PairType
