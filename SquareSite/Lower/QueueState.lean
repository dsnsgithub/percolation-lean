module

public import SquareSite.Core.Base
public import SquareSite.Lower.BatchKernel
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Public exploration state and Lemma 1 (geometric slot bound)

Defines the BFS/queue public state `PubState` and proves Lemma 1 from
`checkerboard_and_layer_coupling.pdf`:
1. Every minority child already has one of its majority neighbors in `assigned`.
2. When two majority children of one parent succeed, their shared majority neighbor is a
   neighbor of the first child, so by the time the second child reaches the head of the FIFO
   queue, that shared neighbor is already in `assigned`.

Thus every `L`-typed site has at most one unassigned majority neighbor when expanded. -/

@[expose] public section

namespace SquareSite.Comparison.TwoType

/-- A queued successful column: site, incoming step sign (`true` = `+`, `false` = `-`),
and slot type (`F` = up to 2 majority slots, `L` = at most 1 majority slot). -/
structure QItem where
  site : Site
  dir : Bool
  typ : SlotType
  deriving DecidableEq, Repr

/-- Public state of the queue exploration (bits and ordering, no hidden marks or layers). -/
structure PubState where
  assigned : Finset Site
  successes : Finset Site
  expanded : Finset Site
  queue : List QItem
  deriving DecidableEq

/-- Full state atom of the coupled exploration: public state, revealed open layer sites on
`assigned \ {(0,0)}`, and retained marks aligned with `st.queue`. -/
structure Atom where
  st : PubState
  η : Finset LayerSite
  marks : List Mark

/-- The non-root box of radius `n + 1`: `ball (n + 1) \ {(0, 0)}`. -/
def boxR (n : ℕ) : Finset Site := ball (n + 1) \ {(0, 0)}

/-- The layer sites above `boxR n`. -/
def layerBoxR (n : ℕ) : Finset LayerSite := (boxR n) ×ˢ Finset.univ

theorem not_origin_mem_boxR (n : ℕ) : (0, 0) ∉ boxR n := by
  simp [boxR]

theorem mem_ball_zero (z : Site) : z ∈ ball 0 ↔ z = (0, 0) := by
  simp [ball, reached]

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

/-- Incoming parent step check: `x` was reached from `p` along orientation `dir`, meaning
`p` is one of `min1 x dir` or `min2 x dir`. -/
def isParentOf (p x : Site) (dir : Bool) : Prop :=
  p = min1 x dir ∨ p = min2 x dir

/-- Lemma 1 (first claim): if `p` is `x`'s parent (in `expanded`, so `neighbors p ⊆ assigned`),
and `y` is an unassigned minority child of `(x, dir)`, then `y` already has a majority neighbor
in `assigned`. -/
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

/-- Lemma 1 (second claim): the two majority children `maj1 x dir` and `maj2 x dir` share a
common majority neighbor, which is a neighbor of each of them. -/
theorem lemma1_shared_majority (x : Site) (dir : Bool) :
    (maj2 (maj1 x dir) dir ∈ neighbors (maj2 x dir)) ∧
    (maj1 (maj2 x dir) dir ∈ neighbors (maj1 x dir)) := by
  cases dir <;> constructor <;> simp [maj1, maj2, neighbors]

/-- The parent-link property for a child of `x` along a majority step. -/
theorem isParentOf_maj1 (x : Site) (dir : Bool) : isParentOf x (maj1 x dir) dir := by
  left; cases dir <;> simp [maj1, min1]

theorem isParentOf_maj2 (x : Site) (dir : Bool) : isParentOf x (maj2 x dir) dir := by
  right; cases dir <;> simp [maj2, min2]

/-- The parent-link property for a child of `x` along a minority step. -/
theorem isParentOf_min1 (x : Site) (dir : Bool) : isParentOf x (min1 x dir) (!dir) := by
  left; cases dir <;> simp [min1]

theorem isParentOf_min2 (x : Site) (dir : Bool) : isParentOf x (min2 x dir) (!dir) := by
  right; cases dir <;> simp [min2]

/-- Queue slot-bound invariant: for every `L`-typed item `q[i]` in `queue`, either one of its
two majority neighbors is already in `assigned`, OR there is an earlier item `q[j]` (`j < i`)
in `queue` such that one of `q[i]`'s majority neighbors is in `neighbors q[j].site`. -/
def QueueSlotInv (assigned : Finset Site) (q : List QItem) : Prop :=
  ∀ (i : ℕ) (hi : i < q.length),
    q[i].typ = .L →
    (maj1 q[i].site q[i].dir ∈ assigned ∨ maj2 q[i].site q[i].dir ∈ assigned) ∨
    ∃ (j : ℕ) (hj : j < i),
      maj1 q[i].site q[i].dir ∈ neighbors q[j].site ∨
      maj2 q[i].site q[i].dir ∈ neighbors q[j].site

/-- If the head of a queue satisfying `QueueSlotInv` has type `L`, then it already has at most
one unassigned majority neighbor. -/
theorem head_majSlots_le_one {assigned : Finset Site} {hd : QItem} {rest : List QItem}
    (hinv : QueueSlotInv assigned (hd :: rest)) (hL : hd.typ = .L) :
    (majSlots assigned hd.site hd.dir).length ≤ 1 := by
  have h0 := hinv 0 (by simp) hL
  rcases h0 with hass | ⟨j, hj, _⟩
  · exact majSlots_length_le_one_of_mem hass
  · omega

/-- Advancing `QueueSlotInv` when popping `hd`, adding `neighbors hd.site` to `assigned`,
and appending `newItems` to `rest`. -/
theorem queueSlotInv_step {assigned : Finset Site} {hd : QItem} {rest newItems : List QItem}
    (hinv : QueueSlotInv assigned (hd :: rest))
    (hnew : ∀ (i : ℕ) (hi : i < newItems.length),
      newItems[i].typ = .L →
      (maj1 newItems[i].site newItems[i].dir ∈ assigned ∪ neighbors hd.site ∨
       maj2 newItems[i].site newItems[i].dir ∈ assigned ∪ neighbors hd.site) ∨
      ∃ (j : ℕ) (hj : j < i),
        maj1 newItems[i].site newItems[i].dir ∈ neighbors newItems[j].site ∨
        maj2 newItems[i].site newItems[i].dir ∈ neighbors newItems[j].site) :
    QueueSlotInv (assigned ∪ neighbors hd.site) (rest ++ newItems) := by
  intro i hi hL
  by_cases hlt : i < rest.length
  · have hget : (rest ++ newItems)[i] = rest[i] := List.getElem_append_left hlt
    rw [hget] at hL ⊢
    have hprev := hinv (i + 1) (by simp; omega) (by simpa using hL)
    simp only [List.getElem_cons_succ] at hprev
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
    rw [hget] at hL ⊢
    rcases hnew (i - rest.length) hi' hL with hass | ⟨j, hj, hnbr⟩
    · exact Or.inl hass
    · right
      refine ⟨rest.length + j, by omega, ?_⟩
      have hgetj : (rest ++ newItems)[rest.length + j]'(by simp; omega) = newItems[j] := by
        rw [List.getElem_append_right (by omega)]
        simp
      simpa [hgetj] using hnbr

/-- The complete geometric and structural invariant for a public state after `k` queue steps
(within horizon `n`, so `k ≤ n`). -/
structure ValidPub (n k : ℕ) (st : PubState) : Prop where
  hk : k ≤ n
  origin_expanded : (0, 0) ∈ st.expanded
  expanded_sub_succ : st.expanded ⊆ st.successes
  succ_sub_ass : st.successes ⊆ st.assigned
  ass_sub_ball : st.assigned ⊆ ball (k + 1)
  expanded_nbrs : ∀ z ∈ st.expanded, neighbors z ⊆ st.assigned
  queue_nodup : (st.queue.map QItem.site).Nodup
  queue_disj_expanded : ∀ q ∈ st.queue, q.site ∉ st.expanded
  queue_sub_succ : ∀ q ∈ st.queue, q.site ∈ st.successes
  succ_eq_union : ∀ z ∈ st.successes, z ∈ st.expanded ∨ ∃ q ∈ st.queue, q.site = z
  queue_parent : ∀ q ∈ st.queue, ∃ p ∈ st.expanded, isParentOf p q.site q.dir
  queue_slot : QueueSlotInv st.assigned st.queue
  expanded_card_or_empty : st.queue = [] ∨ st.expanded.card = k + 1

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

/-- Full validity invariant for a coupled state atom `(st, η, marks)` at step `k ≤ n`. -/
structure ValidAtom (n k : ℕ) (a : Atom) : Prop where
  pub : ValidPub n k a.st
  marks_len : a.marks.length = a.st.queue.length
  η_sub : a.η ⊆ assignedLayer a.st
  expanded_reach : ∀ z ∈ a.st.expanded,
    ∃ j : Fin 2, openPath layerAdjacent (fun v ↦ v ∈ insertRoot a.η) ((0, 0), 0) (z, j)
  queue_reach : ∀ (i : ℕ) (hi : i < a.st.queue.length) (hm : i < a.marks.length),
    ∀ j : Fin 2, hasLayer a.st.queue[i].dir a.marks[i].toMark0 j = true →
      openPath layerAdjacent (fun v ↦ v ∈ insertRoot a.η) ((0, 0), 0) (a.st.queue[i].site, j)

theorem openPath_mono {V : Type*} {edge : V → V → Prop} {occ₁ occ₂ : V → Prop} {x z : V}
    (hsub : ∀ v, occ₁ v → occ₂ v) (hp : openPath edge occ₁ x z) : openPath edge occ₂ x z := by
  rcases hp with ⟨hx, hpath⟩
  refine ⟨hsub x hx, ?_⟩
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1, hsub _ hstep.2⟩

end SquareSite.Comparison.TwoType
