module

public import SquareSite.Model

/-! # Hierarchical 3×3 blocks

A deterministic, topology-free renormalisation scheme. A level-0 block is a site; it is good
when the site is open. A level-(k+1) block is a 3×3 array of level-k blocks; it is good when at
most one of its nine sub-blocks is bad. The skeleton of a block is the union of the skeletons
of its good sub-blocks. We prove that skeletons of good blocks are open-connected, that
skeletons of adjacent good blocks are joined by an open path, and hence that if every block
containing the origin is good then the origin lies in an infinite open cluster. -/

@[expose] public section

namespace SquareSite.Blocks

/-- Offsets of the nine sub-blocks. -/
def offs : Finset (ℤ × ℤ) := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1

theorem mem_offs {d : ℤ × ℤ} : d ∈ offs ↔ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  simp [offs, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- The sub-block of the block with index `c` at offset `d`. -/
def sub (c d : ℤ × ℤ) : ℤ × ℤ := (3 * c.1 + d.1, 3 * c.2 + d.2)

/-- Two offsets on a common side (boundary row or column) of the 3×3 array. -/
def SameSide (d₁ d₂ : ℤ × ℤ) : Prop :=
  (d₁.1 = 1 ∧ d₂.1 = 1) ∨ (d₁.1 = -1 ∧ d₂.1 = -1) ∨ (d₁.2 = 1 ∧ d₂.2 = 1) ∨
    (d₁.2 = -1 ∧ d₂.2 = -1)

instance (d₁ d₂ : ℤ × ℤ) : Decidable (SameSide d₁ d₂) := by unfold SameSide; infer_instance

/-- Admissible patterns of bad sub-blocks (`B d` means the sub-block at offset `d` is bad):
* at most one bad sub-block on each side,
* no corner is cut off by its two edge neighbours,
* if the centre is bad, at most one further sub-block is bad.
These are exactly the patterns for which the good sub-blocks are grid-connected and every side
keeps two good cells; there are 16 minimal forbidden pairs and 28 forbidden triples
`{centre, x, y}`. -/
def Admissible (B : ℤ × ℤ → Prop) : Prop :=
  (∀ d₁ ∈ offs, ∀ d₂ ∈ offs, SameSide d₁ d₂ → B d₁ → B d₂ → d₁ = d₂) ∧
  (∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ¬ (B (s, 0) ∧ B (0, t))) ∧
  (B (0, 0) → ∀ d₁ ∈ offs, ∀ d₂ ∈ offs, d₁ ≠ (0, 0) → d₂ ≠ (0, 0) → B d₁ → B d₂ → d₁ = d₂)

/-- Level-0 blocks are sites (good iff open); a level-(k+1) block is good iff its pattern of
bad level-k sub-blocks is admissible. -/
def Good (o : Site → Bool) : ℕ → ℤ × ℤ → Prop
  | 0, c => o c = true
  | k + 1, c => Admissible (fun d => ¬ Good o k (sub c d))

def Skel (o : Site → Bool) : ℕ → ℤ × ℤ → Set Site
  | 0, c => {z | z = c ∧ o c = true}
  | k + 1, c => {z | ∃ d ∈ offs, Good o k (sub c d) ∧ z ∈ Skel o k (sub c d)}

/-- Open nearest-neighbour step. -/
def Adj (o : Site → Bool) (u v : Site) : Prop := o u = true ∧ o v = true ∧ v ∈ neighbors u

/-- Joined by a (possibly empty) open path. -/
def Conn (o : Site → Bool) : Site → Site → Prop := Relation.ReflTransGen (Adj o)

variable {o : Site → Bool}

theorem mem_neighbors_symm {u v : Site} (h : v ∈ neighbors u) : u ∈ neighbors v := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  omega

theorem adj_symm {u v : Site} (h : Adj o u v) : Adj o v u :=
  ⟨h.2.1, h.1, mem_neighbors_symm h.2.2⟩

theorem conn_symm {u v : Site} (h : Conn o u v) : Conn o v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

theorem conn_trans {u v w : Site} (h₁ : Conn o u v) (h₂ : Conn o v w) : Conn o u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reach_of_conn {u v : Site} (hu : Reach o u) (h : Conn o u v) : Reach o v := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact Reach.step ih hbc.2.2 hbc.2.1

theorem skel_open : ∀ (k : ℕ) (c : ℤ × ℤ) (z : Site), z ∈ Skel o k c → o z = true
  | 0, c, z, hz => by
    obtain ⟨rfl, h⟩ := hz
    exact h
  | k + 1, c, z, hz => by
    obtain ⟨d, _, _, hz⟩ := hz
    exact skel_open k _ z hz

/-! ## Grid combinatorics of the 3×3 array -/

/-- Connectivity of a 3×3 grid with at most one removed cell, for any relation that is
reflexive, symmetric and transitive through good cells, and holds between adjacent good cells. -/
theorem grid_conn (G : ℤ × ℤ → Prop)
    (hG : ∀ d₁ ∈ offs, ∀ d₂ ∈ offs, ¬ G d₁ → ¬ G d₂ → d₁ = d₂)
    (R : ℤ × ℤ → ℤ × ℤ → Prop)
    (hrefl : ∀ a, G a → R a a)
    (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, G b → R a b → R b c → R a c)
    (hadj : ∀ a b, G a → G b → (b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1)) → R a b) :
    ∀ a ∈ offs, ∀ b ∈ offs, G a → G b → R a b := by
  -- adjacency in all four directions
  have hA : ∀ a b, G a → G b →
      (b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1) ∨ a = (b.1 + 1, b.2) ∨ a = (b.1, b.2 + 1)) →
      R a b := by
    intro a b ha hb h
    rcases h with h | h | h | h
    · exact hadj a b ha hb (Or.inl h)
    · exact hadj a b ha hb (Or.inr h)
    · exact hsymm _ _ (hadj b a hb ha (Or.inl h))
    · exact hsymm _ _ (hadj b a hb ha (Or.inr h))
  have mo : ∀ x y : ℤ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → ((x, y) : ℤ × ℤ) ∈ offs := by
    intro x y h1 h2 h3 h4
    exact mem_offs.mpr ⟨h1, h2, h3, h4⟩
  -- every good cell is joined to a hub
  suffices hub : ∃ h, G h ∧ ∀ a ∈ offs, G a → R a h by
    obtain ⟨h, hh, hub⟩ := hub
    intro a ha b hb ga gb
    exact htrans a h b hh (hub a ha ga) (hsymm _ _ (hub b hb gb))
  by_cases h0 : G (0, 0)
  · refine ⟨(0, 0), h0, ?_⟩
    intro a ha ga
    obtain ⟨a1, a2⟩ := a
    obtain ⟨h1, h2, h3, h4⟩ := mem_offs.mp ha
    simp only at h1 h2 h3 h4
    -- the cell is the centre, an edge cell, or a corner
    by_cases hc : a1 = 0 ∧ a2 = 0
    · obtain ⟨rfl, rfl⟩ := hc
      exact hrefl _ h0
    by_cases he : a1 = 0 ∨ a2 = 0
    · apply hA _ _ ga h0
      simp only [Prod.mk.injEq]
      omega
    · -- corner: one of its two edge neighbours is good
      have hx : (a1, 0) ∈ offs := mo _ _ h1 h2 (by norm_num) (by norm_num)
      have hy : (0, a2) ∈ offs := mo _ _ (by norm_num) (by norm_num) h3 h4
      by_cases gx : G (a1, 0)
      · have ha2 : a2 = 1 ∨ a2 = -1 := by omega
        have ha1 : a1 = 1 ∨ a1 = -1 := by omega
        refine htrans _ (a1, 0) _ gx (hA _ _ ga gx ?_) (hA _ _ gx h0 ?_)
        · rcases ha2 with rfl | rfl <;> simp
        · rcases ha1 with rfl | rfl <;> simp
      · have gy : G (0, a2) := by
          by_contra gy
          have := hG _ hx _ hy gx gy
          simp only [Prod.mk.injEq] at this
          omega
        have ha2 : a2 = 1 ∨ a2 = -1 := by omega
        have ha1 : a1 = 1 ∨ a1 = -1 := by omega
        refine htrans _ (0, a2) _ gy (hA _ _ ga gy ?_) (hA _ _ gy h0 ?_)
        · rcases ha1 with rfl | rfl <;> simp
        · rcases ha2 with rfl | rfl <;> simp
  · -- the centre is bad, so every other cell is good: walk around the ring
    have gd : ∀ d ∈ offs, d ≠ (0, 0) → G d := by
      intro d hd hne
      by_contra gd
      exact hne (hG _ hd _ (mo 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) gd h0)
    have g : ∀ x y : ℤ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → ¬ (x = 0 ∧ y = 0) → G (x, y) := by
      intro x y h1 h2 h3 h4 h5
      apply gd _ (mo x y h1 h2 h3 h4)
      simp only [ne_eq, Prod.mk.injEq]
      exact h5
    have s : ∀ x y x' y' : ℤ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → ¬ (x = 0 ∧ y = 0) →
        -1 ≤ x' → x' ≤ 1 → -1 ≤ y' → y' ≤ 1 → ¬ (x' = 0 ∧ y' = 0) →
        ((x' = x + 1 ∧ y' = y) ∨ (x' = x ∧ y' = y + 1) ∨ (x = x' + 1 ∧ y = y') ∨
          (x = x' ∧ y = y' + 1)) → R (x, y) (x', y') := by
      intro x y x' y' h1 h2 h3 h4 h5 h1' h2' h3' h4' h5' hh
      apply hA _ _ (g x y h1 h2 h3 h4 h5) (g x' y' h1' h2' h3' h4' h5')
      simp only [Prod.mk.injEq]
      exact hh
    have t : ∀ a b c, G b → R a b → R b c → R a c := htrans
    have G10 := g 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have G11 := g 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have G01 := g 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have Gm11 := g (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have Gm10 := g (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have Gm1m1 := g (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have G0m1 := g 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have G1m1 := g 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have r1 : R (1, 1) (1, 0) := s _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have r2 : R (0, 1) (1, 1) := s _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have r3 : R (-1, 1) (0, 1) := s _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have r4 : R (-1, 0) (-1, 1) := s _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have r5 : R (1, -1) (1, 0) := s _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have r6 : R (0, -1) (1, -1) := s _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have r7 : R (-1, -1) (0, -1) := s _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have q2 := t _ _ _ G11 r2 r1
    have q3 := t _ _ _ G01 r3 q2
    have q4 := t _ _ _ Gm11 r4 q3
    have q6 := t _ _ _ G1m1 r6 r5
    have q7 := t _ _ _ G0m1 r7 q6
    refine ⟨(1, 0), G10, ?_⟩
    intro a ha ga
    obtain ⟨a1, a2⟩ := a
    obtain ⟨h1, h2, h3, h4⟩ := mem_offs.mp ha
    simp only at h1 h2 h3 h4
    have hne : ¬ (a1 = 0 ∧ a2 = 0) := by
      rintro ⟨rfl, rfl⟩
      exact h0 ga
    have : (a1 = 1 ∧ a2 = 0) ∨ (a1 = 1 ∧ a2 = 1) ∨ (a1 = 0 ∧ a2 = 1) ∨ (a1 = -1 ∧ a2 = 1) ∨
        (a1 = -1 ∧ a2 = 0) ∨ (a1 = -1 ∧ a2 = -1) ∨ (a1 = 0 ∧ a2 = -1) ∨ (a1 = 1 ∧ a2 = -1) := by
      omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrefl _ G10
    · exact r1
    · exact q2
    · exact q3
    · exact q4
    · exact q7
    · exact q6
    · exact r5



/-! ## The admissible-pattern grid lemma -/

/-- Adjacency of offsets. -/
def AdjZ (a b : ℤ × ℤ) : Prop :=
  b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1) ∨ a = (b.1 + 1, b.2) ∨ a = (b.1, b.2 + 1)

instance (a b : ℤ × ℤ) : Decidable (AdjZ a b) := by unfold AdjZ; infer_instance

def chainOK : List (ℤ × ℤ) → Bool
  | a :: b :: t => decide (AdjZ a b) && chainOK (b :: t)
  | _ => true

/-- The eight non-central cells, in cyclic order. -/
def ringL : List (ℤ × ℤ) := [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

/-- The ring with the cell `b` removed, as a path. -/
def ringPath (b : ℤ × ℤ) : List (ℤ × ℤ) := (ringL.rotate (ringL.idxOf b + 1)).take 7

theorem ring_facts : chainOK ringL = true ∧ ∀ b ∈ ringL, chainOK (ringPath b) = true ∧
    b ∉ ringPath b ∧ (∀ x ∈ ringPath b, x ∈ ringL) ∧ ∀ a ∈ ringL, a ≠ b → a ∈ ringPath b := by
  decide

theorem mem_ringL {a : ℤ × ℤ} (ha : a ∈ offs) (h0 : a ≠ (0, 0)) : a ∈ ringL := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨h1, h2, h3, h4⟩ := mem_offs.mp ha
  simp only at h1 h2 h3 h4
  have : (a1 = 1 ∧ a2 = 0) ∨ (a1 = 1 ∧ a2 = 1) ∨ (a1 = 0 ∧ a2 = 1) ∨ (a1 = -1 ∧ a2 = 1) ∨
      (a1 = -1 ∧ a2 = 0) ∨ (a1 = -1 ∧ a2 = -1) ∨ (a1 = 0 ∧ a2 = -1) ∨ (a1 = 1 ∧ a2 = -1) := by
    simp only [ne_eq, Prod.mk.injEq] at h0
    omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ringL]

theorem ringL_offs {a : ℤ × ℤ} (ha : a ∈ ringL) : a ∈ offs ∧ a ≠ (0, 0) := by
  simp only [ringL, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨mem_offs.mpr (by norm_num), by simp⟩

/-- Along a path of adjacent good cells, every cell is related to the head. -/
theorem chain_head (G : ℤ × ℤ → Prop) (R : ℤ × ℤ → ℤ × ℤ → Prop)
    (hrefl : ∀ a, G a → R a a)
    (htrans : ∀ a b c, G b → R a b → R b c → R a c)
    (hA : ∀ a b, G a → G b → AdjZ a b → R a b) :
    ∀ (h : ℤ × ℤ) (t : List (ℤ × ℤ)), chainOK (h :: t) = true → (∀ x ∈ h :: t, G x) →
      ∀ a ∈ h :: t, R a h
  | h, [], _, hg, a, ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact hrefl _ (hg _ (by simp))
  | h, h' :: t, hc, hg, a, ha => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hrefl _ (hg _ (by simp))
    · have ih := chain_head G R hrefl htrans hA h' t hc.2
        (fun x hx => hg x (List.mem_cons_of_mem _ hx)) a ha
      have gh : G h := hg _ (by simp)
      have gh' : G h' := hg _ (by simp)
      exact htrans _ _ _ gh' ih (hA _ _ gh' gh (by
        rcases hc.1 with e | e | e | e
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr e))
        · exact Or.inl e
        · exact Or.inr (Or.inl e)))

theorem chain_all (G : ℤ × ℤ → Prop) (R : ℤ × ℤ → ℤ × ℤ → Prop)
    (hrefl : ∀ a, G a → R a a) (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, G b → R a b → R b c → R a c)
    (hA : ∀ a b, G a → G b → AdjZ a b → R a b) (l : List (ℤ × ℤ))
    (hc : chainOK l = true) (hg : ∀ x ∈ l, G x) : ∀ a ∈ l, ∀ b ∈ l, R a b := by
  cases l with
  | nil => simp
  | cons h t =>
    intro a ha b hb
    have gh : G h := hg _ (by simp)
    exact htrans _ _ _ gh (chain_head G R hrefl htrans hA h t hc hg a ha)
      (hsymm _ _ (chain_head G R hrefl htrans hA h t hc hg b hb))

/-- Connectivity of the good cells of an admissible pattern. -/
theorem grid_conn_adm (G : ℤ × ℤ → Prop) (hG : Admissible (fun d => ¬ G d))
    (R : ℤ × ℤ → ℤ × ℤ → Prop)
    (hrefl : ∀ a, G a → R a a)
    (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, G b → R a b → R b c → R a c)
    (hadj : ∀ a b, G a → G b → (b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1)) → R a b) :
    ∀ a ∈ offs, ∀ b ∈ offs, G a → G b → R a b := by
  have hA : ∀ a b, G a → G b → AdjZ a b → R a b := by
    intro a b ha hb h
    rcases h with h | h | h | h
    · exact hadj a b ha hb (Or.inl h)
    · exact hadj a b ha hb (Or.inr h)
    · exact hsymm _ _ (hadj b a hb ha (Or.inl h))
    · exact hsymm _ _ (hadj b a hb ha (Or.inr h))
  have mo : ∀ x y : ℤ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → ((x, y) : ℤ × ℤ) ∈ offs := by
    intro x y h1 h2 h3 h4
    exact mem_offs.mpr ⟨h1, h2, h3, h4⟩
  by_cases h0 : G (0, 0)
  · -- the centre is a hub
    suffices hub : ∀ a ∈ offs, G a → R a (0, 0) by
      intro a ha b hb ga gb
      exact htrans a (0, 0) b h0 (hub a ha ga) (hsymm _ _ (hub b hb gb))
    intro a ha ga
    obtain ⟨a1, a2⟩ := a
    obtain ⟨h1, h2, h3, h4⟩ := mem_offs.mp ha
    simp only at h1 h2 h3 h4
    by_cases hc : a1 = 0 ∧ a2 = 0
    · obtain ⟨rfl, rfl⟩ := hc
      exact hrefl _ h0
    by_cases he : a1 = 0 ∨ a2 = 0
    · apply hA _ _ ga h0
      simp only [AdjZ, Prod.mk.injEq]
      omega
    · have ha2 : a2 = 1 ∨ a2 = -1 := by omega
      have ha1 : a1 = 1 ∨ a1 = -1 := by omega
      by_cases gx : G (a1, 0)
      · refine htrans _ (a1, 0) _ gx (hA _ _ ga gx ?_) (hA _ _ gx h0 ?_)
        · rcases ha2 with rfl | rfl <;> simp [AdjZ]
        · rcases ha1 with rfl | rfl <;> simp [AdjZ]
      · have gy : G (0, a2) := by
          by_contra gy
          exact hG.2.1 a1 a2 ha1 ha2 ⟨gx, gy⟩
        refine htrans _ (0, a2) _ gy (hA _ _ ga gy ?_) (hA _ _ gy h0 ?_)
        · rcases ha1 with rfl | rfl <;> simp [AdjZ]
        · rcases ha2 with rfl | rfl <;> simp [AdjZ]
  · -- the centre is bad: at most one ring cell is bad, walk around the ring
    obtain ⟨rc, rf⟩ := ring_facts
    have hring : ∀ a ∈ offs, G a → a ∈ ringL := fun a ha ga =>
      mem_ringL ha (fun e => h0 (e ▸ ga))
    by_cases hall : ∀ x ∈ ringL, G x
    · intro a ha b hb ga gb
      exact chain_all G R hrefl hsymm htrans hA ringL rc hall a (hring a ha ga) b (hring b hb gb)
    · push_neg at hall
      obtain ⟨b, hb, gb⟩ := hall
      obtain ⟨pc, pnb, psub, pall⟩ := rf b hb
      have hgood : ∀ x ∈ ringPath b, G x := by
        intro x hx
        by_contra gx
        have hx' := ringL_offs (psub x hx)
        have hb' := ringL_offs hb
        have := hG.2.2 h0 x hx'.1 b hb'.1 hx'.2 hb'.2 gx gb
        exact pnb (this ▸ hx)
      intro a ha c hc ga gc
      have ma : a ∈ ringPath b := pall a (hring a ha ga) (fun e => gb (e ▸ ga))
      have mc : c ∈ ringPath b := pall c (hring c hc gc) (fun e => gb (e ▸ gc))
      exact chain_all G R hrefl hsymm htrans hA _ pc hgood a ma c mc

/-! ## Block radii and regions -/

/-- Radius of a level-k block: a level-k block is a square of side `3 ^ k = 2 * rad k + 1`. -/
def rad : ℕ → ℤ
  | 0 => 0
  | k + 1 => 3 * rad k + 1

theorem two_rad_add_one (k : ℕ) : 2 * rad k + 1 = 3 ^ k := by
  induction k with
  | zero => simp [rad]
  | succ k ih => simp only [rad, pow_succ]; linarith

theorem le_rad (k : ℕ) : (k : ℤ) ≤ rad k := by
  induction k with
  | zero => simp [rad]
  | succ k ih => simp only [rad]; push_cast; linarith

theorem rad_nonneg (k : ℕ) : 0 ≤ rad k := le_trans (by positivity) (le_rad k)

theorem offs_cases {d : ℤ × ℤ} (hd : d ∈ offs) :
    (d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1) ∧ (d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_offs.mp hd
  omega

/-- One coordinate of the nesting estimate. -/
theorem nest_coord {k : ℕ} {x c d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (h : |x - 3 ^ k * (3 * c + d)| ≤ rad k) : |x - 3 ^ (k + 1) * c| ≤ rad (k + 1) := by
  have e := two_rad_add_one k
  simp only [rad, pow_succ]
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  rcases hd with rfl | rfl | rfl <;> constructor <;> nlinarith

theorem skel_region : ∀ (k : ℕ) (c : ℤ × ℤ) (z : Site), z ∈ Skel o k c →
    |z.1 - 3 ^ k * c.1| ≤ rad k ∧ |z.2 - 3 ^ k * c.2| ≤ rad k
  | 0, c, z, hz => by
    obtain ⟨rfl, -⟩ := hz
    simp [rad]
  | k + 1, c, z, hz => by
    obtain ⟨d, hd, -, hz⟩ := hz
    obtain ⟨h1, h2⟩ := skel_region k _ z hz
    obtain ⟨c1, c2⟩ := offs_cases hd
    exact ⟨nest_coord c1 h1, nest_coord c2 h2⟩

/-! ## Connectivity of skeletons -/

theorem m_offs {x y : ℤ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (h3 : -1 ≤ y) (h4 : y ≤ 1) :
    ((x, y) : ℤ × ℤ) ∈ offs := mem_offs.mpr ⟨h1, h2, h3, h4⟩

theorem pick3 (P Q : ℤ → Prop)
    (hP : ∀ s t : ℤ, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → ¬ P s → ¬ P t → s = t)
    (hQ : ∀ s t : ℤ, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → ¬ Q s → ¬ Q t → s = t) :
    ∃ t : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ P t ∧ Q t := by
  by_contra hn
  have h : ∀ t : ℤ, -1 ≤ t → t ≤ 1 → ¬ P t ∨ ¬ Q t := fun t h1 h2 => by
    by_cases hp : P t
    · exact Or.inr fun hq => hn ⟨t, h1, h2, hp, hq⟩
    · exact Or.inl hp
  have P01 := hP (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have P02 := hP (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have P12 := hP 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Q01 := hQ (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Q02 := hQ (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Q12 := hQ 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases h (-1) (by norm_num) (by norm_num) with a | a <;>
  rcases h 0 (by norm_num) (by norm_num) with b | b <;>
  rcases h 1 (by norm_num) (by norm_num) with c | c
  · exact absurd (P01 a b) (by norm_num)
  · exact absurd (P01 a b) (by norm_num)
  · exact absurd (P02 a c) (by norm_num)
  · exact absurd (Q12 b c) (by norm_num)
  · exact absurd (P12 b c) (by norm_num)
  · exact absurd (Q02 a c) (by norm_num)
  · exact absurd (Q01 a b) (by norm_num)
  · exact absurd (Q01 a b) (by norm_num)

theorem skel_conn : ∀ k : ℕ,
    (∀ c, Good o k c → (Skel o k c).Nonempty) ∧
    (∀ c, Good o k c → ∀ u ∈ Skel o k c, ∀ v ∈ Skel o k c, Conn o u v) ∧
    (∀ c c', Good o k c → Good o k c' → (c' = (c.1 + 1, c.2) ∨ c' = (c.1, c.2 + 1)) →
      ∃ u ∈ Skel o k c, ∃ v ∈ Skel o k c', Conn o u v)
  | 0 => by
    refine ⟨fun c hc => ⟨c, rfl, hc⟩, ?_, ?_⟩
    · rintro c - u ⟨rfl, -⟩ v ⟨rfl, -⟩
      exact Relation.ReflTransGen.refl
    · intro c c' hc hc' h
      refine ⟨c, ⟨rfl, hc⟩, c', ⟨rfl, hc'⟩, Relation.ReflTransGen.single ⟨hc, hc', ?_⟩⟩
      rcases h with rfl | rfl <;> simp [neighbors]
  | k + 1 => by
    obtain ⟨hne, hcon, hadj⟩ := skel_conn k
    have m00 : ((0, 0) : ℤ × ℤ) ∈ offs := m_offs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have m10 : ((1, 0) : ℤ × ℤ) ∈ offs := m_offs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      by_cases h0 : Good o k (sub c (0, 0))
      · obtain ⟨z, hz⟩ := hne _ h0
        exact ⟨z, (0, 0), m00, h0, hz⟩
      · have mm10 : ((-1, 0) : ℤ × ℤ) ∈ offs := m_offs (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        by_cases h1 : Good o k (sub c (1, 0))
        · obtain ⟨z, hz⟩ := hne _ h1
          exact ⟨z, (1, 0), m10, h1, hz⟩
        · have h2 : Good o k (sub c (-1, 0)) := by
            by_contra h2
            have := hc.2.2 h0 _ m10 _ mm10 (by simp) (by simp) h1 h2
            simp at this
          obtain ⟨z, hz⟩ := hne _ h2
          exact ⟨z, (-1, 0), mm10, h2, hz⟩
    · intro c hc
      have key := grid_conn_adm (fun d => Good o k (sub c d)) hc
        (fun a b => ∀ u ∈ Skel o k (sub c a), ∀ v ∈ Skel o k (sub c b), Conn o u v)
        (fun a ha => hcon _ ha)
        (fun a b h u hu v hv => conn_symm (h v hv u hu))
        (fun a b d hb hab hbd u hu v hv => by
          obtain ⟨w, hw⟩ := hne _ hb
          exact conn_trans (hab u hu w hw) (hbd w hw v hv))
        (fun a b ha hb h u hu v hv => by
          have hh : sub c b = ((sub c a).1 + 1, (sub c a).2) ∨
              sub c b = ((sub c a).1, (sub c a).2 + 1) := by
            rcases h with rfl | rfl
            · left; ext <;> simp [sub] <;> ring
            · right; ext <;> simp [sub] <;> ring
          obtain ⟨x, hx, y, hy, hxy⟩ := hadj _ _ ha hb hh
          exact conn_trans (hcon _ ha u hu x hx) (conn_trans hxy (hcon _ hb y hy v hv)))
      rintro u ⟨a, ha, ga, hu⟩ v ⟨b, hb, gb, hv⟩
      exact key a ha b hb ga gb u hu v hv
    · intro c c' hc hc' h
      rcases h with rfl | rfl
      · obtain ⟨t, ht1, ht2, g1, g2⟩ := pick3 (fun t => Good o k (sub c (1, t)))
          (fun t => Good o k (sub (c.1 + 1, c.2) (-1, t)))
          (fun s t h1 h2 h3 h4 hs ht => by
            have := hc.1 _ (m_offs (by norm_num) (by norm_num) h1 h2) _
              (m_offs (by norm_num) (by norm_num) h3 h4) (by simp [SameSide]) hs ht
            simpa using this)
          (fun s t h1 h2 h3 h4 hs ht => by
            have := hc'.1 _ (m_offs (by norm_num) (by norm_num) h1 h2) _
              (m_offs (by norm_num) (by norm_num) h3 h4) (by simp [SameSide]) hs ht
            simpa using this)
        obtain ⟨x, hx, y, hy, hxy⟩ := hadj _ _ g1 g2
          (Or.inl (by ext <;> simp [sub] <;> ring))
        exact ⟨x, ⟨(1, t), m_offs (by norm_num) (by norm_num) ht1 ht2, g1, hx⟩,
          y, ⟨(-1, t), m_offs (by norm_num) (by norm_num) ht1 ht2, g2, hy⟩, hxy⟩
      · obtain ⟨t, ht1, ht2, g1, g2⟩ := pick3 (fun t => Good o k (sub c (t, 1)))
          (fun t => Good o k (sub (c.1, c.2 + 1) (t, -1)))
          (fun s t h1 h2 h3 h4 hs ht => by
            have := hc.1 _ (m_offs h1 h2 (by norm_num) (by norm_num)) _
              (m_offs h3 h4 (by norm_num) (by norm_num)) (by simp [SameSide]) hs ht
            simpa using this)
          (fun s t h1 h2 h3 h4 hs ht => by
            have := hc'.1 _ (m_offs h1 h2 (by norm_num) (by norm_num)) _
              (m_offs h3 h4 (by norm_num) (by norm_num)) (by simp [SameSide]) hs ht
            simpa using this)
        obtain ⟨x, hx, y, hy, hxy⟩ := hadj _ _ g1 g2
          (Or.inr (by ext <;> simp [sub] <;> ring))
        exact ⟨x, ⟨(t, 1), m_offs ht1 ht2 (by norm_num) (by norm_num), g1, hx⟩,
          y, ⟨(t, -1), m_offs ht1 ht2 (by norm_num) (by norm_num), g2, hy⟩, hxy⟩

/-! ## All blocks around the origin good implies percolation -/

theorem sub_zero_zero : sub (0, 0) (0, 0) = (0, 0) := by simp [sub]

theorem origin_mem_skel (h : ∀ k, Good o k (0, 0)) : ∀ k, ((0, 0) : Site) ∈ Skel o k (0, 0)
  | 0 => ⟨rfl, h 0⟩
  | k + 1 => ⟨(0, 0), m_offs (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      by rw [sub_zero_zero]; exact h k, by rw [sub_zero_zero]; exact origin_mem_skel h k⟩

theorem far_point (h : ∀ k, Good o k (0, 0)) (k : ℕ) :
    ∃ z, Reach o z ∧ rad k < |z.1| + |z.2| := by
  have m10 : ((1, 0) : ℤ × ℤ) ∈ offs := m_offs (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have e := two_rad_add_one k
  have hconn := (skel_conn (o := o) (k + 1)).2.1 (0, 0) (h (k + 1))
  have h0 := origin_mem_skel h (k + 1)
  have hreach0 : Reach o (0, 0) := Reach.origin (h 0)
  have hpow : (0 : ℤ) < 3 ^ k := by positivity
  have hrad := rad_nonneg k
  -- some edge-middle sub-block of the block `(k+1, (0,0))` is good
  have hd : ∃ d : ℤ × ℤ, (d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1)) ∧ Good o k (sub (0, 0) d) := by
    by_cases g1 : Good o k (sub (0, 0) (1, 0))
    · exact ⟨_, Or.inl rfl, g1⟩
    by_cases g2 : Good o k (sub (0, 0) (-1, 0))
    · exact ⟨_, Or.inr (Or.inl rfl), g2⟩
    by_cases g3 : Good o k (sub (0, 0) (0, 1))
    · exact ⟨_, Or.inr (Or.inr rfl), g3⟩
    exact absurd ⟨g1, g3⟩ ((h (k + 1)).2.1 1 1 (Or.inl rfl) (Or.inl rfl))
  obtain ⟨d, hd, g⟩ := hd
  have hdo : d ∈ offs := by
    rcases hd with rfl | rfl | rfl <;> exact mem_offs.mpr (by norm_num)
  obtain ⟨z, hz⟩ := (skel_conn (o := o) k).1 _ g
  refine ⟨z, reach_of_conn hreach0 (hconn _ h0 z ⟨d, hdo, g, hz⟩), ?_⟩
  have hr := skel_region k _ z hz
  have a1 := abs_nonneg z.1
  have a2 := abs_nonneg z.2
  rcases hd with rfl | rfl | rfl
  · have := hr.1
    simp only [sub] at this
    rw [abs_le] at this
    have : rad k < |z.1| := by rw [lt_abs]; left; nlinarith
    linarith
  · have := hr.1
    simp only [sub] at this
    rw [abs_le] at this
    have : rad k < |z.1| := by rw [lt_abs]; right; nlinarith
    linarith
  · have := hr.2
    simp only [sub] at this
    rw [abs_le] at this
    have : rad k < |z.2| := by rw [lt_abs]; left; nlinarith
    linarith

/-- Deterministic core: if every block containing the origin is good, the origin's open
cluster is infinite. -/
theorem infinite_of_good (h : ∀ k, Good o k (0, 0)) : (Set.ofPred (Reach o)).Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image (fun z : Site => |z.1| + |z.2|)).bddAbove
  obtain ⟨z, hz, hfar⟩ := far_point h M.toNat
  have h1 : |z.1| + |z.2| ≤ M := hM ⟨z, hz, rfl⟩
  have h2 := le_rad M.toNat
  have h3 : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
  linarith

/-! ## Locality -/

/-- The sites of the level-k block with index `c`. -/
def region (k : ℕ) (c : ℤ × ℤ) : Finset Site :=
  Finset.Icc (3 ^ k * c.1 - rad k) (3 ^ k * c.1 + rad k) ×ˢ
    Finset.Icc (3 ^ k * c.2 - rad k) (3 ^ k * c.2 + rad k)

theorem mem_region {k : ℕ} {c : ℤ × ℤ} {z : Site} :
    z ∈ region k c ↔ |z.1 - 3 ^ k * c.1| ≤ rad k ∧ |z.2 - 3 ^ k * c.2| ≤ rad k := by
  simp only [region, Finset.mem_product, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem region_sub_subset {k : ℕ} {c d : ℤ × ℤ} (hd : d ∈ offs) :
    region k (sub c d) ⊆ region (k + 1) c := by
  intro z hz
  rw [mem_region] at hz ⊢
  obtain ⟨c1, c2⟩ := offs_cases hd
  exact ⟨nest_coord c1 hz.1, nest_coord c2 hz.2⟩

theorem region_disjoint {k : ℕ} {c c' : ℤ × ℤ} (h : c ≠ c') :
    Disjoint (region k c) (region k c') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [mem_region, abs_le, abs_le] at hz hz'
  have e := two_rad_add_one k
  have hpow : (0 : ℤ) < 3 ^ k := by positivity
  apply h
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := c'
  simp only at hz hz'
  have k1 : c1 = d1 := by
    rcases lt_trichotomy c1 d1 with l | l | l
    · have : 3 ^ k * c1 + 3 ^ k ≤ 3 ^ k * d1 := by nlinarith
      linarith [hz.1.1, hz.1.2, hz'.1.1, hz'.1.2]
    · exact l
    · have : 3 ^ k * d1 + 3 ^ k ≤ 3 ^ k * c1 := by nlinarith
      linarith [hz.1.1, hz.1.2, hz'.1.1, hz'.1.2]
  have k2 : c2 = d2 := by
    rcases lt_trichotomy c2 d2 with l | l | l
    · have : 3 ^ k * c2 + 3 ^ k ≤ 3 ^ k * d2 := by nlinarith
      linarith [hz.2.1, hz.2.2, hz'.2.1, hz'.2.2]
    · exact l
    · have : 3 ^ k * d2 + 3 ^ k ≤ 3 ^ k * c2 := by nlinarith
      linarith [hz.2.1, hz.2.2, hz'.2.1, hz'.2.2]
  rw [k1, k2]

theorem admissible_congr {B B' : ℤ × ℤ → Prop} (h : ∀ d ∈ offs, (B d ↔ B' d)) :
    Admissible B ↔ Admissible B' := by
  have m0 : ((0, 0) : ℤ × ℤ) ∈ offs := mem_offs.mpr (by norm_num)
  have ms : ∀ s : ℤ, (s = 1 ∨ s = -1) → ((s, 0) : ℤ × ℤ) ∈ offs ∧ ((0, s) : ℤ × ℤ) ∈ offs := by
    rintro s (rfl | rfl) <;> exact ⟨mem_offs.mpr (by norm_num), mem_offs.mpr (by norm_num)⟩
  unfold Admissible
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun d₁ m₁ d₂ m₂ hs b₁ b₂ => h1 d₁ m₁ d₂ m₂ hs ((h _ m₁).mpr b₁) ((h _ m₂).mpr b₂),
      fun s t hs ht hb => h2 s t hs ht ⟨(h _ (ms s hs).1).mpr hb.1, (h _ (ms t ht).2).mpr hb.2⟩,
      fun b0 d₁ m₁ d₂ m₂ n₁ n₂ b₁ b₂ =>
        h3 ((h _ m0).mpr b0) d₁ m₁ d₂ m₂ n₁ n₂ ((h _ m₁).mpr b₁) ((h _ m₂).mpr b₂)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun d₁ m₁ d₂ m₂ hs b₁ b₂ => h1 d₁ m₁ d₂ m₂ hs ((h _ m₁).mp b₁) ((h _ m₂).mp b₂),
      fun s t hs ht hb => h2 s t hs ht ⟨(h _ (ms s hs).1).mp hb.1, (h _ (ms t ht).2).mp hb.2⟩,
      fun b0 d₁ m₁ d₂ m₂ n₁ n₂ b₁ b₂ =>
        h3 ((h _ m0).mp b0) d₁ m₁ d₂ m₂ n₁ n₂ ((h _ m₁).mp b₁) ((h _ m₂).mp b₂)⟩

theorem good_congr : ∀ (k : ℕ) (c : ℤ × ℤ) {o o' : Site → Bool},
    (∀ z ∈ region k c, o z = o' z) → (Good o k c ↔ Good o' k c)
  | 0, c, o, o', h => by
    have : c ∈ region 0 c := by rw [mem_region]; simp [rad]
    simp only [Good, h c this]
  | k + 1, c, o, o', h => by
    simp only [Good]
    have hs : ∀ d ∈ offs, (Good o k (sub c d) ↔ Good o' k (sub c d)) := fun d hd =>
      good_congr k _ (fun z hz => h z (region_sub_subset hd hz))
    exact admissible_congr fun d hd => not_congr (hs d hd)

end SquareSite.Blocks
