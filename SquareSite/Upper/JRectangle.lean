module

public import SquareSite.Upper.JGraph
public import SquareSite.Duality.Rectangle

/-! # Planar duality on rectangles for the self-matching graph `J`

For every colouring of `[0, m] × [0, n]`, there is either an open `J`-crossing from left
to right or a closed `J*`-crossing from bottom to top.

This adapts `SquareSite.Duality.Rectangle` by pairing checkerboard unit cells around their
closed corners on even cells (`c.1 + c.2` even, where `J` carries both diagonals) and around
their open corners on odd cells (`c.1 + c.2` odd, where `J*` carries both diagonals).
-/

@[expose] public section

namespace SquareSite.Upper

open SquareSite.Duality SquareSite.Comparison Finset

/-- Even-cell predicate for the unit cell with lower-left corner `c`. -/
def isEvenCell (c : Site) : Bool := decide ((c.1 + c.2) % 2 = 0)

/-- Pairing of mixed sides inside a unit cell for `(J, J*)`. -/
def pairJ (evenCell : Bool) (b : Fin 4 → Bool) (i j : Fin 4) : Bool :=
  if evenCell then pairB (fun k ↦ !b k) i j else pairB b i j

theorem pairJ_symm : ∀ (e : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairJ e b i j = pairJ e b j i := by decide

theorem pairJ_mixed : ∀ (e : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairJ e b i j = true → mixedB b i = true ∧ mixedB b j = true := by decide

theorem pairJ_ne : ∀ (e : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairJ e b i j = true → i ≠ j := by decide

theorem pairJ_exists : ∀ (e : Bool) (b : Fin 4 → Bool) (i : Fin 4),
    mixedB b i = true → ∃ j, pairJ e b i j = true := by decide

theorem pairJ_unique : ∀ (e : Bool) (b : Fin 4 → Bool) (i j k : Fin 4),
    pairJ e b i j = true → pairJ e b i k = true → j = k := by decide

/-- On an odd cell (`e = false`), paired open endpoints are linked by a nearest-neighbour open
path inside the cell; on an even cell (`e = true`), any two corners are `J`-adjacent. -/
theorem pairJ_openLink : ∀ (b : Fin 4 → Bool) (i j : Fin 4),
    pairJ false b i j = true →
      openEnd b i = openEnd b j ∨ openEnd b j = openEnd b i + 1 ∨ openEnd b i = openEnd b j + 1 ∨
        (openEnd b j = openEnd b i + 2 ∧
          (b (openEnd b i + 1) = true ∨ b (openEnd b i - 1) = true)) := by decide

/-- On an even cell (`e = true`), paired closed endpoints are linked by a nearest-neighbour
closed path inside the cell. -/
theorem pairJ_closedLink : ∀ (b : Fin 4 → Bool) (i j : Fin 4),
    pairJ true b i j = true →
      closedEnd b i = closedEnd b j ∨ closedEnd b j = closedEnd b i + 1 ∨
        closedEnd b i = closedEnd b j + 1 ∨
        (closedEnd b j = closedEnd b i + 2 ∧
          (b (closedEnd b i + 1) = false ∨ b (closedEnd b i - 1) = false)) := by decide

def jPartnerIndex (e : Bool) (b : Fin 4 → Bool) (i : Fin 4) : Fin 4 :=
  if pairJ e b i 0 then 0 else if pairJ e b i 1 then 1 else if pairJ e b i 2 then 2 else 3

theorem jPartnerIndex_spec : ∀ (e : Bool) (b : Fin 4 → Bool) (i : Fin 4),
    mixedB b i = true → pairJ e b i (jPartnerIndex e b i) = true := by decide

def jPairGraph (col : Site → Bool) (m n : ℕ) : SimpleGraph {e // e ∈ edgesFS m n} where
  Adj e f := e ≠ f ∧ ∃ c ∈ cells m n, ∃ i j : Fin 4,
    side c i = e.1 ∧ side c j = f.1 ∧ pairJ (isEvenCell c) (colorsAt col c) i j = true
  symm := ⟨fun _ _ ⟨hne, c, hc, i, j, hi, hj, hp⟩ ↦
    ⟨hne.symm, c, hc, j, i, hj, hi, pairJ_symm _ _ _ _ ▸ hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def jPartner (col : Site → Bool) (c : Site) (e : Edge) : Edge :=
  side c (jPartnerIndex (isEvenCell c) (colorsAt col c) (sideIndex c e))

open Classical in
theorem jDegree_eq (col : Site → Bool) (m n : ℕ) (e : {e // e ∈ edgesFS m n}) :
    (jPairGraph col m n).degree e = if mixedG col e.1 then (cellsOf m n e.1).card else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hmix
  · symm
    refine Finset.card_bij
      (fun c hc ↦ ⟨jPartner col c e.1, side_mem_edges (Finset.mem_filter.1 hc).1 _⟩) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc, i, hi⟩ := Finset.mem_filter.1 hc
      have hm : mixedB (colorsAt col c) i = true := (mixed_side col c i).2 (by rw [hi]; exact hmix)
      have hp := jPartnerIndex_spec (isEvenCell c) _ i hm
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, c, hc, i, _, hi, ?_, hp⟩
      · have h' := congrArg Subtype.val h
        simp only [jPartner, sideIndex_spec hi] at h'
        exact pairJ_ne _ _ _ _ hp (side_inj c (hi.trans h'))
      · simp only [jPartner, sideIndex_spec hi]
    · intro c₁ hc₁ c₂ hc₂ h
      obtain ⟨-, i₁, hi₁⟩ := Finset.mem_filter.1 hc₁
      obtain ⟨-, i₂, hi₂⟩ := Finset.mem_filter.1 hc₂
      have h' := congrArg Subtype.val h
      simp only [jPartner, sideIndex_spec hi₁, sideIndex_spec hi₂] at h'
      have hm := (mixed_side col c₁ i₁).2 (by rw [hi₁]; exact hmix)
      exact two_cells (hi₂.trans hi₁.symm) h'.symm
        (pairJ_ne _ _ _ _ (jPartnerIndex_spec _ _ _ hm))
    · intro f hf
      rw [SimpleGraph.mem_neighborFinset] at hf
      obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := hf
      refine ⟨c, Finset.mem_filter.2 ⟨hc, i, hi⟩, Subtype.ext ?_⟩
      have hm := (pairJ_mixed _ _ _ _ hp).1
      simp only [jPartner, sideIndex_spec hi]
      rw [pairJ_unique _ _ _ _ _ (jPartnerIndex_spec _ _ _ hm) hp, hj]
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := hf
    exact hmix (hi ▸ (mixed_side col c i).1 (pairJ_mixed _ _ _ _ hp).1)

theorem corner_jNeighbor_even {c : Site} (he : isEvenCell c = true) {k l : Fin 4} (h : k ≠ l) :
    corner c l ∈ jNeighbors (corner c k) := by
  have hev : (c.1 + c.2) % 2 = 0 := of_decide_eq_true he
  rcases c with ⟨x, y⟩
  dsimp only at hev
  match k, l with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl h
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
    dsimp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold jNeighbors
    split_ifs <;> simp <;> omega

theorem corner_jDualNeighbor_odd {c : Site} (ho : isEvenCell c = false) {k l : Fin 4} (h : k ≠ l) :
    corner c l ∈ jDualNeighbors (corner c k) := by
  have hodd : (c.1 + c.2) % 2 ≠ 0 := by
    intro h0; exact Bool.false_ne_true (ho.symm.trans (decide_eq_true h0))
  rcases c with ⟨x, y⟩
  dsimp only at hodd
  match k, l with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl h
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
    dsimp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold jDualNeighbors
    split_ifs <;> simp <;> omega

theorem neighbors_subset_jNeighbors (z : Site) : neighbors z ⊆ jNeighbors z :=
  (neighbors_subset_hNeighbors z).trans (hNeighbors_subset_jNeighbors z)

theorem neighbors_subset_jDualNeighbors (z : Site) : neighbors z ⊆ jDualNeighbors z := by
  intro w hw
  rw [jNeighbors_shift_dual]
  have h1 : (w.1 + 1, w.2) ∈ neighbors (z.1 + 1, z.2) := by
    rcases z with ⟨x, y⟩; rcases w with ⟨u, v⟩
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw ⊢
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact neighbors_subset_jNeighbors _ h1

theorem jDualNeighbors_step_le {v w : Site} (h : w ∈ jDualNeighbors v) :
    |w.1 - v.1| ≤ 1 ∧ |w.2 - v.2| ≤ 1 := by
  have h' := jNeighbors_step_le (jNeighbors_shift_dual.mp h)
  rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  simp only at h' ⊢
  exact ⟨by simpa [add_sub_add_right_eq_sub] using h'.1, h'.2⟩

def jOpenConn (col : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ v ∈ jNeighbors u ∧ inBox m n v ∧ col v = true

def jClosedConn (col : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ v ∈ jDualNeighbors u ∧ inBox m n v ∧ col v = false

def jOpenStep (c : Site → Bool) (m n : ℕ) (u v : Site) : Prop :=
  v ∈ jNeighbors u ∧ inBoard m n v ∧ c v = true

def jDualClosedStep (c : Site → Bool) (m n : ℕ) (u v : Site) : Prop :=
  v ∈ jDualNeighbors u ∧ inBoard m n v ∧ c v = false

/-- An open `J`-crossing of `[0, m] × [0, n]` from the left column `x = 0` to `x = m`. -/
def jOpenCrossingLR (c : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b : Site, inBoard m n a ∧ a.1 = 0 ∧ c a = true ∧ b.1 = (m : ℤ) ∧
    Relation.ReflTransGen (jOpenStep c m n) a b

/-- A closed `J*`-crossing of `[0, m] × [0, n]` from the bottom row `y = 0` to `y = n`. -/
def jDualClosedCrossingBT (c : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b : Site, inBoard m n a ∧ a.2 = 0 ∧ c a = false ∧ b.2 = (n : ℤ) ∧
    Relation.ReflTransGen (jDualClosedStep c m n) a b

theorem jAdj_links {col : Site → Bool} {m n : ℕ} {e f : {e // e ∈ edgesFS m n}}
    (h : (jPairGraph col m n).Adj e f) :
    jOpenConn col m n (openEndG col e.1) (openEndG col f.1) ∧
      jClosedConn col m n (closedEndG col e.1) (closedEndG col f.1) := by
  obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := h
  obtain ⟨hmi, hmj⟩ := pairJ_mixed _ _ _ _ hp
  rw [← hi, ← hj, (openEndG_side col c i hmi).1, (openEndG_side col c j hmj).1,
    (openEndG_side col c i hmi).2, (openEndG_side col c j hmj).2]
  have hopen := openEnd_open _ j hmj
  have hclosed := closedEnd_closed _ j hmj
  cases he : isEvenCell c
  · rw [he] at hp
    constructor
    · rcases pairJ_openLink _ i j hp with h | h | h | ⟨h, h' | h'⟩
      · rw [h]; exact .refl
      · rw [h] at hopen ⊢
        exact .single ⟨neighbors_subset_jNeighbors _ (corner_neighbor c _), corner_mem_box hc _, hopen⟩
      · refine .single ⟨neighbors_subset_jNeighbors _ ?_, corner_mem_box hc _, hopen⟩
        rw [h]; exact corner_neighbor' c _
      · have e2 : openEnd (colorsAt col c) j = openEnd (colorsAt col c) i + 1 + 1 := by
          rw [h, add_assoc]; rfl
        refine Relation.ReflTransGen.head
          ⟨neighbors_subset_jNeighbors _ (corner_neighbor c _), corner_mem_box hc _, h'⟩
          (.single ⟨neighbors_subset_jNeighbors _ ?_, corner_mem_box hc _, hopen⟩)
        rw [e2]; exact corner_neighbor c _
      · have e2 : openEnd (colorsAt col c) j = openEnd (colorsAt col c) i - 1 - 1 := by
          rw [h]; generalize openEnd (colorsAt col c) i = k; revert k; decide
        have s1 := corner_neighbor' c (openEnd (colorsAt col c) i - 1)
        rw [sub_add_cancel] at s1
        have s2 := corner_neighbor' c (openEnd (colorsAt col c) i - 1 - 1)
        rw [sub_add_cancel] at s2
        refine Relation.ReflTransGen.head
          ⟨neighbors_subset_jNeighbors _ s1, corner_mem_box hc _, h'⟩
          (.single ⟨neighbors_subset_jNeighbors _ ?_, corner_mem_box hc _, hopen⟩)
        rw [e2]; exact s2
    · by_cases hkl : closedEnd (colorsAt col c) i = closedEnd (colorsAt col c) j
      · rw [hkl]; exact .refl
      · exact .single ⟨corner_jDualNeighbor_odd he hkl, corner_mem_box hc _, hclosed⟩
  · rw [he] at hp
    constructor
    · by_cases hkl : openEnd (colorsAt col c) i = openEnd (colorsAt col c) j
      · rw [hkl]; exact .refl
      · exact .single ⟨corner_jNeighbor_even he hkl, corner_mem_box hc _, hopen⟩
    · rcases pairJ_closedLink _ i j hp with h | h | h | ⟨h, h' | h'⟩
      · rw [h]; exact .refl
      · rw [h] at hclosed ⊢
        exact .single ⟨neighbors_subset_jDualNeighbors _ (corner_neighbor c _),
          corner_mem_box hc _, hclosed⟩
      · refine .single ⟨neighbors_subset_jDualNeighbors _ ?_, corner_mem_box hc _, hclosed⟩
        rw [h]; exact corner_neighbor' c _
      · have e2 : closedEnd (colorsAt col c) j = closedEnd (colorsAt col c) i + 1 + 1 := by
          rw [h, add_assoc]; rfl
        refine Relation.ReflTransGen.head
          ⟨neighbors_subset_jDualNeighbors _ (corner_neighbor c _), corner_mem_box hc _, h'⟩
          (.single ⟨neighbors_subset_jDualNeighbors _ ?_, corner_mem_box hc _, hclosed⟩)
        rw [e2]; exact corner_neighbor c _
      · have e2 : closedEnd (colorsAt col c) j = closedEnd (colorsAt col c) i - 1 - 1 := by
          rw [h]; generalize closedEnd (colorsAt col c) i = k; revert k; decide
        have s1 := corner_neighbor' c (closedEnd (colorsAt col c) i - 1)
        rw [sub_add_cancel] at s1
        have s2 := corner_neighbor' c (closedEnd (colorsAt col c) i - 1 - 1)
        rw [sub_add_cancel] at s2
        refine Relation.ReflTransGen.head
          ⟨neighbors_subset_jDualNeighbors _ s1, corner_mem_box hc _, h'⟩
          (.single ⟨neighbors_subset_jDualNeighbors _ ?_, corner_mem_box hc _, hclosed⟩)
        rw [e2]; exact s2

theorem jReach_links {col : Site → Bool} {m n : ℕ} {e w : {e // e ∈ edgesFS m n}}
    (h : (jPairGraph col m n).Reachable e w) :
    jOpenConn col m n (openEndG col e.1) (openEndG col w.1) ∧
      jClosedConn col m n (closedEndG col e.1) (closedEndG col w.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ hab ih =>
    exact ⟨Relation.ReflTransGen.trans ih.1 (jAdj_links hab).1,
      Relation.ReflTransGen.trans ih.2 (jAdj_links hab).2⟩

theorem jOpen_extract (c : Site → Bool) (m n : ℕ) {a b : Site} (ha : a.1 = -1)
    (hb : b.1 = (m : ℤ) + 1) (h : jOpenConn (aug c m n) m n a b) : jOpenCrossingLR c m n := by
  suffices H : ∀ w, jOpenConn (aug c m n) m n a w → jOpenCrossingLR c m n ∨ w.1 = -1 ∨
      (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.1 = 0 ∧ c s = true ∧
        Relation.ReflTransGen (jOpenStep c m n) s w) by
    rcases H b h with h | h | ⟨hw, -⟩
    · exact h
    · omega
    · exact absurd hw.2.1 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hnb, hbox, hcol⟩ := hstep
    have hdx := (abs_le.mp (jNeighbors_step_le hnb).1)
    obtain ⟨x, y⟩ := u
    obtain ⟨z, t⟩ := v
    simp only [inBox] at hbox
    simp only at hdx
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases hz : z = -1
      · exact .inr (.inl hz)
      · simp only at hu
        have hz0 : z = 0 := by omega
        obtain ⟨hc, h1, h2⟩ := aug_true hcol (by simp; omega) (by simp; omega)
        have hv : inBoard m n (z, t) := by simp only [inBoard]; simp at h1 h2; omega
        exact .inr (.inr ⟨hv, (z, t), hv, hz0, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases hz : z = -1
      · exact .inr (.inl hz)
      by_cases hz' : z = (m : ℤ) + 1
      · exact .inl ⟨s, (x, y), hs, hs0, hsc, by simp only; omega, hpath⟩
      obtain ⟨hc, h1, h2⟩ := aug_true hcol (by simpa using hz) (by simpa using hz')
      have hv : inBoard m n (z, t) := by simp only [inBoard]; simp at h1 h2; omega
      exact .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨hnb, hv, hc⟩⟩)

theorem jClosed_extract (c : Site → Bool) (m n : ℕ) {a b : Site} (ha : a.2 = -1)
    (hb : b.2 = (n : ℤ) + 1) (h : jClosedConn (aug c m n) m n a b) : jDualClosedCrossingBT c m n := by
  suffices H : ∀ w, jClosedConn (aug c m n) m n a w → jDualClosedCrossingBT c m n ∨ w.2 = -1 ∨
      (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.2 = 0 ∧ c s = false ∧
        Relation.ReflTransGen (jDualClosedStep c m n) s w) by
    rcases H b h with h | h | ⟨hw, -⟩
    · exact h
    · omega
    · exact absurd hw.2.2.2 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hnb, hbox, hcol⟩ := hstep
    have hdy := (abs_le.mp (jDualNeighbors_step_le hnb).2)
    obtain ⟨x, y⟩ := u
    obtain ⟨z, t⟩ := v
    simp only [inBox] at hbox
    simp only at hdy
    obtain ⟨h1, h2, h3⟩ := aug_false hcol
    simp only at h1 h2 h3
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases ht : t = -1
      · exact .inr (.inl ht)
      · simp only at hu
        have hc : c (z, t) = false := by rcases h3 with h3 | h3 | h3 <;> omega
        have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
        exact .inr (.inr ⟨hv, (z, t), hv, by simp only; omega, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases ht : t = -1
      · exact .inr (.inl ht)
      by_cases ht' : t = (n : ℤ) + 1
      · exact .inl ⟨s, (x, y), hs, hs0, hsc, by simp only; omega, hpath⟩
      have hc : c (z, t) = false := by rcases h3 with h3 | h3 | h3 <;> omega
      have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
      exact .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨hnb, hv, hc⟩⟩)

/-- **Planar duality on rectangles for `(J, J*)`.** For every colouring of `[0, m] × [0, n]`,
there is either an open `J`-crossing from left to right or a closed `J*`-crossing from
bottom to top. -/
theorem jCrossing_dichotomy (c : Site → Bool) (m n : ℕ) :
    jOpenCrossingLR c m n ∨ jDualClosedCrossingBT c m n := by
  classical
  have hm : (m : ℤ) ≥ 0 := by positivity
  have hn : (n : ℤ) ≥ 0 := by positivity
  have hcell : ((-1 : ℤ), (-1 : ℤ)) ∈ cells m n := by
    simp only [cells, Finset.mem_product, Finset.mem_Icc]; omega
  let e0 : {e // e ∈ edgesFS m n} := ⟨side (-1, -1) 0, side_mem_edges hcell 0⟩
  have he0 : e0.1 = ((-1, -1), false) := rfl
  have hmix0 : mixedG (aug c m n) e0.1 := by
    rw [he0]; simp only [mixedG, ep0, ep1, aug]; (split_ifs <;> simp_all); omega
  have hodd0 : Odd ((jPairGraph (aug c m n) m n).degree e0) := by
    rw [jDegree_eq]; split_ifs
    rw [cellsOf_eq, he0, Finset.filter_insert, Finset.filter_singleton]
    simp [otherCell, cells]
  obtain ⟨w, hw, hr, hodd⟩ := exists_odd_reachable _ e0 hodd0
  rw [jDegree_eq] at hodd
  split_ifs at hodd with hmix
  swap
  · exact absurd hodd (by decide)
  rw [cellsOf_eq] at hodd
  have hcases := odd_edges c m n w.1 hmix (odd_card_pair (otherCell_ne _) _ hodd)
  obtain ⟨hlo, hlc⟩ := jReach_links hr
  have o0 : openEndG (aug c m n) e0.1 = (-1, -1) := by
    rw [he0]; simp [openEndG, ep0, aug]
  have c0 : closedEndG (aug c m n) e0.1 = (0, -1) := by
    rw [he0]; simp [closedEndG, ep0, ep1, aug]
  rw [o0] at hlo
  rw [c0] at hlc
  rcases hcases with h | h | h | h
  · left
    have : openEndG (aug c m n) w.1 = ((m : ℤ) + 1, -1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact jOpen_extract c m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · right
    have : closedEndG (aug c m n) w.1 = (0, (n : ℤ) + 1) := by
      rw [h]; simp only [closedEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact jClosed_extract c m n (a := (0, -1)) rfl rfl (this ▸ hlc)
  · left
    have : openEndG (aug c m n) w.1 = ((m : ℤ) + 1, (n : ℤ) + 1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact jOpen_extract c m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · exact absurd (Subtype.ext h) hw

end SquareSite.Upper
