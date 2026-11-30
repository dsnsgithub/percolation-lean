module

public import SquareSite.Peierls
public import SquareSite.Duality.Crossing
public import Mathlib.Combinatorics.SimpleGraph.Paths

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

end SquareSite
