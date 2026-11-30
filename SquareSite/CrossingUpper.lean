module

public import SquareSite.Peierls
public import SquareSite.Duality.Crossing
public import SquareSite.Duality.Rectangle
public import SquareSite.Duality.Exclusion
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A finite-size crossing criterion for an upper bound on the critical probability.

Boxes `[0,2^(k+1)] × [0,2^k]`, alternately horizontal and vertical, are crossed the long way.
Consecutive crossings meet, so if every box with `k ≥ 1` is crossed and the three sites
`(0,0), (1,0), (2,0)` are open, the origin percolates. A box fails to be crossed only if a
closed *-path crosses it the short way, which a union bound controls.

The two planar inputs are the rectangle crossing dichotomy and its exclusion half, in the
form proved on branch `pc/site-duality` (`crossing_dichotomy`, `crossing_exclusion`). Here they
are explicit hypotheses. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval ENNReal

namespace SquareSite

open Duality Comparison

/-- Reflection in the diagonal. -/
def swapSite (z : Site) : Site := (z.2, z.1)

def tr (d : Site → Bool) : Site → Bool := fun z ↦ d (swapSite z)

@[simp] theorem swapSite_swapSite (z : Site) : swapSite (swapSite z) = z := rfl

theorem tr_tr (d : Site → Bool) : tr (tr d) = d := rfl

theorem neighbors_coord {u v : Site} (h : v ∈ neighbors u) :
    v.1 ≤ u.1 + 1 ∧ u.1 ≤ v.1 + 1 ∧ v.2 ≤ u.2 + 1 ∧ u.2 ≤ v.2 + 1 := by
  obtain ⟨a, b⟩ := u
  obtain ⟨x, y⟩ := v
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
  simp only
  omega

theorem neighbors_symm {u v : Site} (h : v ∈ neighbors u) : u ∈ neighbors v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨x, y⟩ := v
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h ⊢
  omega

theorem mem_neighbors_swap {u v : Site} :
    swapSite v ∈ neighbors (swapSite u) ↔ v ∈ neighbors u := by
  obtain ⟨a, b⟩ := u
  obtain ⟨x, y⟩ := v
  simp only [swapSite, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

theorem matching_of_neighbors {u v : Site} (h : v ∈ neighbors u) : matchingAdjacent u v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨x, y⟩ := v
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
  simp only [matchingAdjacent, ne_eq, Prod.ext_iff]
  omega

theorem starAdj_symm {u v : Site} (h : starAdj u v) : starAdj v u := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨Ne.symm h0, by omega, by omega, by omega, by omega⟩

theorem starAdj_swap {u v : Site} (h : starAdj u v) : starAdj (swapSite u) (swapSite v) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨fun e ↦ h0 ?_, h3, h4, h1, h2⟩
  have := congrArg swapSite e
  simpa using this

theorem reach_tr_of {d : Site → Bool} {w : Site} (h : Reach d w) :
    Reach (tr d) (swapSite w) := by
  induction h with
  | origin h => exact Reach.origin h
  | step _ edge h ih => exact Reach.step ih (mem_neighbors_swap.mpr edge) h

theorem reach_tr {d : Site → Bool} {z : Site} : Reach (tr d) z ↔ Reach d (swapSite z) :=
  ⟨fun h ↦ reach_tr_of (d := tr d) h, fun h ↦ reach_tr_of h⟩

/-- Unrestricted open nearest-neighbour steps. -/
def openNN (d : Site → Bool) (u v : Site) : Prop := v ∈ neighbors u ∧ d v = true

theorem reach_of_openNN {d : Site → Bool} {u v : Site} (hu : Reach d u)
    (h : Relation.ReflTransGen (openNN d) u v) : Reach d v := by
  induction h with
  | refl => exact hu
  | tail _ hs ih => exact Reach.step ih hs.1 hs.2

theorem openNN_of_board {d : Site → Bool} {m n : ℕ} {u v : Site}
    (h : Relation.ReflTransGen (openStep d m n) u v) : Relation.ReflTransGen (openNN d) u v := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨hs.1, hs.2.2⟩

theorem openNN_reverse {d : Site → Bool} {m n : ℕ} {a w : Site} (ha : d a = true)
    (h : Relation.ReflTransGen (openStep d m n) a w) : Relation.ReflTransGen (openNN d) w a := by
  have key : ∀ v, Relation.ReflTransGen (openStep d m n) a v →
      d v = true ∧ Relation.ReflTransGen (openNN d) v a := by
    intro v hv
    induction hv with
    | refl => exact ⟨ha, .refl⟩
    | tail _ hs ih => exact ⟨hs.2.2, Relation.ReflTransGen.head ⟨neighbors_symm hs.1, ih.1⟩ ih.2⟩
  exact (key w h).2

theorem board_of_path {d : Site → Bool} {m n : ℕ} {a b : Site} (ha : inBoard m n a)
    (h : Relation.ReflTransGen (openStep d m n) a b) : inBoard m n b := by
  induction h with
  | refl => exact ha
  | tail _ hs _ => exact hs.2.1

/-- A crossing from the bottom row of a tall board contains a crossing of a lower board. -/
theorem restrict_BT {d : Site → Bool} {m N n : ℕ} (hnN : n ≤ N) {a b : Site}
    (ha : inBoard m n a) (hab : Relation.ReflTransGen (openStep d m N) a b) (hb : b.2 = (N : ℤ)) :
    ∃ b', b'.2 = (n : ℤ) ∧ Relation.ReflTransGen (openStep d m n) a b' := by
  have key : ∀ v, Relation.ReflTransGen (openStep d m N) a v →
      (v.2 ≤ n ∧ Relation.ReflTransGen (openStep d m n) a v) ∨
        ∃ b', b'.2 = (n : ℤ) ∧ Relation.ReflTransGen (openStep d m n) a b' := by
    intro v hv
    induction hv with
    | refl => exact .inl ⟨ha.2.2.2, .refl⟩
    | @tail v w _ hs ih =>
      rcases ih with ⟨hv, hr⟩ | h
      · by_cases hw : w.2 ≤ (n : ℤ)
        · obtain ⟨hn', hB, hc⟩ := hs
          exact .inl ⟨hw, hr.tail ⟨hn', ⟨hB.1, hB.2.1, hB.2.2.1, hw⟩, hc⟩⟩
        · have := neighbors_coord hs.1
          exact .inr ⟨v, by omega, hr⟩
      · exact .inr h
  rcases key b hab with ⟨hb', hr⟩ | h
  · exact ⟨b, by omega, hr⟩
  · exact h

/-- Open left-right and bottom-top crossings of the same board meet (from exclusion). -/
theorem crossings_meet
    (hexcl : ∀ (c : Site → Bool) (m n : ℕ), ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n))
    {d : Site → Bool} {m n : ℕ} {a b a' b' : Site}
    (ha : inBoard m n a) (ha1 : a.1 = 0) (hb : b.1 = (m : ℤ))
    (hab : Relation.ReflTransGen (openStep d m n) a b)
    (ha' : inBoard m n a') (ha'2 : a'.2 = 0) (hb' : b'.2 = (n : ℤ))
    (hab' : Relation.ReflTransGen (openStep d m n) a' b') :
    ∃ w, Relation.ReflTransGen (openStep d m n) a w ∧
      Relation.ReflTransGen (openStep d m n) a' w := by
  classical
  by_contra hne
  push Not at hne
  let c' : Site → Bool := fun v ↦ decide (Relation.ReflTransGen (openStep d m n) a v)
  have h1 : openCrossingLR c' m n := by
    refine ⟨a, b, ha, ha1, decide_eq_true .refl, hb, ?_⟩
    have : ∀ v, Relation.ReflTransGen (openStep d m n) a v →
        Relation.ReflTransGen (openStep c' m n) a v := by
      intro v hv
      induction hv with
      | refl => exact .refl
      | tail hav hs ih => exact ih.tail ⟨hs.1, hs.2.1, decide_eq_true (hav.tail hs)⟩
    exact this b hab
  have h2 : closedStarCrossingBT c' m n := by
    refine ⟨a', b', ha', ha'2, decide_eq_false (fun h ↦ hne a' h .refl), hb', ?_⟩
    have : ∀ v, Relation.ReflTransGen (openStep d m n) a' v →
        Relation.ReflTransGen (closedStarStep c' m n) a' v := by
      intro v hv
      induction hv with
      | refl => exact .refl
      | @tail v w hav hs ih =>
        exact ih.tail ⟨matching_of_neighbors hs.1, hs.2.1,
          decide_eq_false (fun h ↦ hne w h (hav.tail hs))⟩
    exact this b' hab'
  exact hexcl c' m n ⟨h1, h2⟩

theorem swap_path {d : Site → Bool} {M N : ℕ} {a b : Site}
    (h : Relation.ReflTransGen (openStep (tr d) M N) a b) :
    Relation.ReflTransGen (openStep d N M) (swapSite a) (swapSite b) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨hn, hB, hc⟩ := hs
    exact ih.tail ⟨mem_neighbors_swap.mpr hn, ⟨hB.2.2.1, hB.2.2.2, hB.1, hB.2.1⟩, hc⟩

/-- One renormalization step: a horizontal crossing of `(2s) × s` and a vertical crossing of
`(2s) × (4s)` (read in the reflected frame) are connected. -/
theorem pair_step
    (hexcl : ∀ (c : Site → Bool) (m n : ℕ), ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n))
    {d : Site → Bool} {s : ℕ} {a b a' b' : Site}
    (ha : inBoard (2 * s) s a) (ha1 : a.1 = 0) (hb : b.1 = ((2 * s : ℕ) : ℤ))
    (hab : Relation.ReflTransGen (openStep d (2 * s) s) a b)
    (ha' : inBoard (4 * s) (2 * s) a') (ha'1 : a'.1 = 0) (hda' : tr d a' = true)
    (hb' : b'.1 = ((4 * s : ℕ) : ℤ))
    (hab' : Relation.ReflTransGen (openStep (tr d) (4 * s) (2 * s)) a' b')
    (hreach : Reach d a) : Reach (tr d) a' := by
  have hσ := swap_path hab'
  obtain ⟨b'', hb''2, hr⟩ := restrict_BT (n := s) (by omega)
    (⟨ha'.2.2.1, ha'.2.2.2, by simp [swapSite, ha'1], by simp [swapSite, ha'1]⟩ :
      inBoard (2 * s) s (swapSite a')) hσ (by simpa [swapSite] using hb')
  obtain ⟨w, haw, hw⟩ := crossings_meet hexcl ha ha1 hb hab
    (⟨ha'.2.2.1, ha'.2.2.2, by simp [swapSite, ha'1], by simp [swapSite, ha'1]⟩ :
      inBoard (2 * s) s (swapSite a')) (by simp [swapSite, ha'1]) hb''2 hr
  have hrw : Reach d w := reach_of_openNN hreach (openNN_of_board haw)
  exact reach_tr.mpr (reach_of_openNN hrw (openNN_reverse hda' hw))

/-- The k-th reflected frame. -/
def frame (o : Site → Bool) (k : ℕ) : Site → Bool := tr^[k] o

theorem frame_succ (o : Site → Bool) (k : ℕ) : frame o (k + 1) = tr (frame o k) :=
  Function.iterate_succ_apply' tr k o

/-- Box k, `[0,2^(k+1)] × [0,2^k]` read in frame k (so vertical for odd k), is crossed the
long way by an open path. -/
def boxCrossed (o : Site → Bool) (k : ℕ) : Prop :=
  openCrossingLR (frame o k) (2 ^ (k + 1)) (2 ^ k)

theorem reach_bottom_row {o : Site → Bool} (h0 : o (0, 0) = true) (h1 : o (1, 0) = true)
    (h2 : o (2, 0) = true) {x : ℤ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : Reach o (x, 0) := by
  have r0 : Reach o (0, 0) := Reach.origin h0
  have r1 : Reach o (1, 0) := Reach.step r0 (by simp [neighbors]) h1
  have r2 : Reach o (2, 0) := Reach.step r1 (by norm_num [neighbors]) h2
  interval_cases x <;> assumption

theorem chain_reach
    (hexcl : ∀ (c : Site → Bool) (m n : ℕ), ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n))
    {o : Site → Bool} (h0 : o (0, 0) = true) (h1 : o (1, 0) = true) (h2 : o (2, 0) = true)
    (hall : ∀ k, boxCrossed o (k + 1)) :
    ∀ k : ℕ, ∀ a b : Site, inBoard (2 ^ (k + 1 + 1)) (2 ^ (k + 1)) a → a.1 = 0 →
      frame o (k + 1) a = true → b.1 = ((2 ^ (k + 1 + 1) : ℕ) : ℤ) →
      Relation.ReflTransGen (openStep (frame o (k + 1)) (2 ^ (k + 1 + 1)) (2 ^ (k + 1))) a b →
      Reach (frame o (k + 1)) a := by
  intro k
  induction k with
  | zero =>
    intro a b ha ha1 _ _ _
    rw [frame_succ]
    apply reach_tr.mpr
    have : swapSite a = (a.2, 0) := by simp [swapSite, ha1]
    rw [this]
    obtain ⟨_, _, h3, h4⟩ := ha
    exact reach_bottom_row h0 h1 h2 h3 (by simpa using h4)
  | succ k ih =>
    intro a' b' ha' ha'1 hda' hb' hab'
    obtain ⟨a, b, ha, ha1, hda, hb, hab⟩ := hall k
    have hr := ih a b ha ha1 hda hb hab
    have e1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have e2 : 2 ^ (k + 1 + 1 + 1) = 4 * 2 ^ (k + 1) := by ring
    rw [e1] at ha hb hab
    rw [e2] at ha' hb' hab'
    rw [e1] at ha' hab'
    rw [frame_succ] at hda' hab' ⊢
    exact pair_step hexcl ha ha1 hb hab ha' ha'1 hda' hb' hab' hr

theorem frame_reach (o : Site → Bool) :
    ∀ k z, Reach (frame o k) z → ∃ z', Reach o z' ∧ z'.1 + z'.2 = z.1 + z.2 := by
  intro k
  induction k with
  | zero => intro z h; exact ⟨z, h, rfl⟩
  | succ k ih =>
    intro z h
    rw [frame_succ] at h
    obtain ⟨z', hz', hs⟩ := ih _ (reach_tr.mp h)
    exact ⟨z', hz', by rw [hs]; simp [swapSite, add_comm]⟩

/-- If the three sites `(0,0),(1,0),(2,0)` are open and every box `k ≥ 1` is crossed, the
origin percolates. -/
theorem infinite_of_boxes
    (hexcl : ∀ (c : Site → Bool) (m n : ℕ), ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n))
    {o : Site → Bool} (h0 : o (0, 0) = true) (h1 : o (1, 0) = true) (h2 : o (2, 0) = true)
    (hall : ∀ k, boxCrossed o (k + 1)) : (Set.ofPred (Reach o)).Infinite := by
  have far : ∀ k : ℕ, ∃ z', Reach o z' ∧ ((2 ^ (k + 1 + 1) : ℕ) : ℤ) ≤ z'.1 + z'.2 := by
    intro k
    obtain ⟨a, b, ha, ha1, hda, hb, hab⟩ := hall k
    have hra := chain_reach hexcl h0 h1 h2 hall k a b ha ha1 hda hb hab
    have hrb := reach_of_openNN hra (openNN_of_board hab)
    have hbB := board_of_path ha hab
    obtain ⟨z', hz', hs⟩ := frame_reach o _ b hrb
    exact ⟨z', hz', by rw [hs, hb]; linarith [hbB.2.2.1]⟩
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image (fun z : Site ↦ z.1 + z.2)).bddAbove
  obtain ⟨z', hz', hle⟩ := far B.toNat
  have h1 : z'.1 + z'.2 ≤ B := hB ⟨z', hz', rfl⟩
  have h2 : B.toNat < 2 ^ (B.toNat + 1 + 1) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h3 : B ≤ ((B.toNat : ℕ) : ℤ) := Int.self_le_toNat B
  have h4 : ((B.toNat : ℕ) : ℤ) < ((2 ^ (B.toNat + 1 + 1) : ℕ) : ℤ) := by exact_mod_cast h2
  linarith

/-- The graph of closed king moves. -/
def closedGraph (d : Site → Bool) : SimpleGraph Site where
  Adj u v := starAdj u v ∧ d u = false ∧ d v = false
  symm := ⟨fun _ _ h ↦ ⟨starAdj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.1 rfl⟩

theorem walk_height {d : Site → Bool} :
    ∀ {u v : Site} (q : (closedGraph d).Walk u v), v.2 - u.2 ≤ q.length
  | _, _, .nil => by simp
  | _, _, .cons h q => by
    have := walk_height q
    have h' := h.1.2.2.2.2
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem walk_closed {d : Site → Bool} :
    ∀ {u v : Site} (q : (closedGraph d).Walk u v), d u = false → ∀ x ∈ q.support, d x = false
  | _, _, .nil, hu, x, hx => by simp at hx; rw [hx]; exact hu
  | _, _, .cons h q, hu, x, hx => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact walk_closed q h.2.2 x hx

/-- A closed bottom-top *-crossing contains a simple closed *-path with as many steps as the
board is high, starting on the bottom row. -/
theorem closedPath_of_crossing {d : Site → Bool} {m n : ℕ} (h : closedStarCrossingBT d m n) :
    ∃ x : ℕ, x ≤ m ∧ ClosedStarPathFrom d n ((x : ℤ), 0) := by
  obtain ⟨a, b, ha, ha2, hda, hb2, hab⟩ := h
  have hreach : ∀ v, Relation.ReflTransGen (closedStarStep d m n) a v →
      (closedGraph d).Reachable a v ∧ d v = false := by
    intro v hv
    induction hv with
    | refl => exact ⟨SimpleGraph.Reachable.refl _, hda⟩
    | tail _ hs ih =>
      exact ⟨ih.1.trans (SimpleGraph.Adj.reachable ⟨hs.1, ih.2, hs.2.2⟩), hs.2.2⟩
  obtain ⟨w⟩ := (hreach b hab).1
  let P := w.bypass
  have hP : P.IsPath := w.bypass_isPath
  have hlen : n ≤ P.length := by
    have := walk_height P
    rw [hb2, ha2] at this
    omega
  refine ⟨a.1.toNat, by have := ha.2.1; omega, fun i ↦ P.getVert i, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := hP.getVert_injOn (by simp only [Set.mem_ofPred]; omega)
      (by simp only [Set.mem_ofPred]; omega) hij
    exact Fin.ext this
  · simp only [Fin.val_zero, SimpleGraph.Walk.getVert_zero]
    exact Prod.ext (by simp only; have := ha.1; omega) ha2
  · intro i
    have := P.adj_getVert_succ (i := i) (by omega)
    simpa using this.1
  · intro i
    exact walk_closed P hda _ (P.getVert_mem_support _)

theorem swapSite_injective : Function.Injective swapSite :=
  fun x y h ↦ by simpa using congrArg swapSite h

theorem closedPath_tr {d : Site → Bool} {ℓ : ℕ} {z : Site}
    (h : ClosedStarPathFrom (tr d) ℓ z) : ClosedStarPathFrom d ℓ (swapSite z) := by
  obtain ⟨c, hi, h0, ha, hc⟩ := h
  exact ⟨swapSite ∘ c, swapSite_injective.comp hi, by simp [h0], fun i ↦ starAdj_swap (ha i),
    fun i ↦ hc i⟩

/-- Start point on the short side of box k, written in the original frame. -/
def startPt (k x : ℕ) : Site := if Even k then ((x : ℤ), 0) else swapSite ((x : ℤ), 0)

theorem closedPath_frame (o : Site → Bool) (ℓ : ℕ) :
    ∀ k z, ClosedStarPathFrom (frame o k) ℓ z →
      ClosedStarPathFrom o ℓ (if Even k then z else swapSite z) := by
  intro k
  induction k with
  | zero => intro z h; simpa [frame] using h
  | succ k ih =>
    intro z h
    rw [frame_succ] at h
    have := ih _ (closedPath_tr h)
    by_cases hk : Even k
    · rw [ite_eq_left hk] at this
      rw [ite_eq_right (by rw [Nat.even_add_one]; exact not_not.mpr hk)]
      exact this
    · rw [ite_eq_right hk, swapSite_swapSite] at this
      rw [ite_eq_left (by rw [Nat.even_add_one]; exact hk)]
      exact this

def boxFail (p : unitInterval) (k : ℕ) : Set Ranks := {u | ¬ boxCrossed (occupiedAt p u) k}

theorem boxFail_subset
    (hdich : ∀ (c : Site → Bool) (m n : ℕ), openCrossingLR c m n ∨ closedStarCrossingBT c m n)
    (p : unitInterval) (k : ℕ) :
    boxFail p k ⊆ ⋃ x ∈ Finset.range (2 ^ (k + 1) + 1), closedPathEventFrom p (2 ^ k) (startPt k x) := by
  intro u hu
  have hc := (hdich (frame (occupiedAt p u) k) (2 ^ (k + 1)) (2 ^ k)).resolve_left hu
  obtain ⟨x, hx, hpath⟩ := closedPath_of_crossing hc
  simp only [mem_iUnion, Finset.mem_range]
  exact ⟨x, by omega, closedPath_frame _ _ k _ hpath⟩

theorem boxFail_measure_le
    (hdich : ∀ (c : Site → Bool) (m n : ℕ), openCrossingLR c m n ∨ closedStarCrossingBT c m n)
    (p : unitInterval) (k : ℕ) :
    marks (boxFail p k) ≤
      ENNReal.ofReal ((2 * 2 ^ k + 1 : ℝ) * 8 ^ (2 ^ k) * (1 - p : ℝ) ^ (2 ^ k + 1)) := by
  refine (measure_mono (boxFail_subset hdich p k)).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hq : (0 : ℝ) ≤ 1 - p := sub_nonneg.mpr p.2.2
  calc _ ≤ ∑ _x ∈ Finset.range (2 ^ (k + 1) + 1),
        ENNReal.ofReal (8 ^ (2 ^ k) * (1 - p : ℝ) ^ (2 ^ k + 1)) :=
        Finset.sum_le_sum fun x _ ↦ closedPathEventFrom_measure_le p _ _
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring

theorem crossing_sum (q : ℝ) (h0 : 0 ≤ q) (h1 : 8 * q < 1) :
    HasSum (fun n : ℕ ↦ (2 * n + 1 : ℝ) * 8 ^ n * q ^ (n + 1))
      (q * (2 * (8 * q / (1 - 8 * q) ^ 2) + 1 / (1 - 8 * q))) := by
  have hr : ‖8 * q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h1
  have hA := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (2 * q)
  have hB := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 8 * q) h1).mul_left q
  convert hA.add hB using 1
  · funext n; ring
  · field_simp

/-- Finite-size crossing criterion, stated as an explicit lower bound on θ. With q = 1-p and
r = 8q < 1: θ(p) ≥ p³ - q(2r/(1-r)² + 1/(1-r)). The planar inputs are hypotheses. -/
theorem crossing_theta_lower
    (hdich : ∀ (c : Site → Bool) (m n : ℕ), openCrossingLR c m n ∨ closedStarCrossingBT c m n)
    (hexcl : ∀ (c : Site → Bool) (m n : ℕ), ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n))
    (p : unitInterval) (hp : 8 * (1 - (p : ℝ)) < 1) :
    (p : ℝ) ^ 3 - (1 - p) * (2 * (8 * (1 - p) / (1 - 8 * (1 - p)) ^ 2) + 1 / (1 - 8 * (1 - p)))
      ≤ theta p := by
  set q : ℝ := 1 - p with hqdef
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hS := crossing_sum q hq0 hp
  let T : Finset Site := {(0, 0), (1, 0), (2, 0)}
  have hsub : (percolates p)ᶜ ⊆ (pattern p T T)ᶜ ∪ ⋃ k : ℕ, boxFail p (k + 1) := by
    intro u hu
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion, not_exists] at hcon
    obtain ⟨hT, hb⟩ := hcon
    have ho := pattern_mem.mp hT
    have h0 : occupiedAt p u (0, 0) = true := by simpa [T] using ho (0, 0) (by simp [T])
    have h1 : occupiedAt p u (1, 0) = true := by simpa [T] using ho (1, 0) (by simp [T])
    have h2 : occupiedAt p u (2, 0) = true := by simpa [T] using ho (2, 0) (by simp [T])
    exact hu (infinite_of_boxes hexcl h0 h1 h2 fun k ↦ by simpa [boxFail] using hb k)
  have hU : marks (⋃ k : ℕ, boxFail p (k + 1)) ≤
      ENNReal.ofReal (q * (2 * (8 * q / (1 - 8 * q) ^ 2) + 1 / (1 - 8 * q))) := by
    let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((2 * n + 1 : ℝ) * 8 ^ n * q ^ (n + 1))
    calc _ ≤ ∑' k : ℕ, marks (boxFail p (k + 1)) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, g (2 ^ (k + 1)) := by
          refine ENNReal.tsum_le_tsum fun k ↦ (boxFail_measure_le hdich p (k + 1)).trans ?_
          simp only [g]
          push_cast
          rfl
      _ ≤ ∑' n : ℕ, g n := tsum_comp_le_tsum_of_injective
          (fun a b h ↦ by have := Nat.pow_right_injective (le_refl 2) h; omega) g
      _ = _ := by
          simp only [g]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hS.summable, hS.tsum_eq]
  have hT : marks.real (pattern p T T) = (p : ℝ) ^ 3 := by
    rw [pattern_mass p (subset_refl _)]
    simp [T]
  have hc : marks.real (percolates p)ᶜ ≤
      (1 - (p : ℝ) ^ 3) + q * (2 * (8 * q / (1 - 8 * q) ^ 2) + 1 / (1 - 8 * q)) := by
    calc _ ≤ marks.real ((pattern p T T)ᶜ ∪ ⋃ k : ℕ, boxFail p (k + 1)) := measureReal_mono hsub
      _ ≤ marks.real (pattern p T T)ᶜ + marks.real (⋃ k : ℕ, boxFail p (k + 1)) :=
          measureReal_union_le _ _
      _ ≤ _ := by
          rw [probReal_compl_eq_one_sub (pattern_measurable p T T), hT]
          gcongr
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hU
  rw [probReal_compl_eq_one_sub (percolates_measurable p)] at hc
  unfold theta
  linarith

/-- Explicit instance: p_c ≤ 37/40 and θ ≥ 2653/64000 on [37/40, 1], given the two planar
inputs. -/
theorem crossing_threshold_bound
    (hdich : ∀ (c : Site → Bool) (m n : ℕ), openCrossingLR c m n ∨ closedStarCrossingBT c m n)
    (hexcl : ∀ (c : Site → Bool) (m n : ℕ), ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n)) :
    (criticalProbability : ℝ) ≤ 37 / 40 ∧
      ∀ p : unitInterval, (37 / 40 : ℝ) ≤ p → (2653 / 64000 : ℝ) ≤ theta p := by
  let p0 : unitInterval := ⟨37 / 40, by norm_num, by norm_num⟩
  have h0 : (2653 / 64000 : ℝ) ≤ theta p0 := by
    have := crossing_theta_lower hdich hexcl p0 (by norm_num [p0])
    norm_num [p0] at this
    linarith
  refine ⟨?_, fun p hp ↦ h0.trans (theta_mono (show p0 ≤ p from hp))⟩
  exact critical_le_of_theta_pos (p := p0) (by linarith)

/-- Unconditional finite-size crossing bound: the planar inputs are discharged by
`Duality.crossing_dichotomy` and `Duality.crossing_exclusion` (proved on `pc/site-duality`). -/
theorem theta_lower_from_crossings (p : unitInterval) (hp : 8 * (1 - (p : ℝ)) < 1) :
    (p : ℝ) ^ 3 - (1 - p) * (2 * (8 * (1 - p) / (1 - 8 * (1 - p)) ^ 2) + 1 / (1 - 8 * (1 - p)))
      ≤ theta p :=
  crossing_theta_lower crossing_dichotomy crossing_exclusion p hp

theorem threshold_from_crossings :
    (criticalProbability : ℝ) ≤ 37 / 40 ∧
      ∀ p : unitInterval, (37 / 40 : ℝ) ≤ p → (2653 / 64000 : ℝ) ≤ theta p :=
  crossing_threshold_bound crossing_dichotomy crossing_exclusion

end SquareSite
