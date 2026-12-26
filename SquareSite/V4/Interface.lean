import SquareSite.V4.Rectangle

/-!
Collapse the exterior of an arbitrary finite set D, keeping its neighbours
and the two terminals in the port set B. An excursion through outside sites
can be replaced by one edge of a finite relation, including a diagonal entry
at each open exterior port. The same relation works for every mask on D.
-/
open SquareSite SquareSite.Comparison Finset
namespace V4.Planar
noncomputable section
set_option maxHeartbeats 1400000

def shortcut (D S : Finset Site) (a b : Site) : Prop :=
  if a ∈ D ∨ b ∈ D then Adj a b else openPath Adj (fun z => z ∈ S) a b

def collapsed (D B S T : Finset Site) (x y : Site) : Prop :=
  openPath (shortcut D S) (fun z => z ∈ B ∧ z ∈ S ∪ T) x y

private theorem terminal {A : Site → Site → Prop} {o : Site → Prop} {x y : Site}
    (h : openPath A o x y) : o y := by
  obtain ⟨hx,hp⟩ := h
  cases hp with
  | refl => exact hx
  | tail _ e => exact e.2

variable {D B S T : Finset Site} {x y : Site}

/-- An initial path compressed up to its most recent visit to B, followed
by a possibly unfinished excursion in the exterior. -/
private def initial (D B S T : Finset Site) (x y : Site) : Prop :=
  ∃ a, collapsed D B S T x a ∧ (a = y ∨
    (a ∉ D ∧ y ∉ D ∧ openPath Adj (fun z => z ∈ S) a y))

private theorem close_initial (h : initial D B S T x y) (hy : y ∈ B) :
    collapsed D B S T x y := by
  obtain ⟨a,ha,rfl | ⟨had,hyd,hp⟩⟩ := h
  · exact ha
  · have he : shortcut D S a y := by simpa [shortcut,had,hyd] using hp
    exact ⟨ha.1,ha.2.tail ⟨he,hy,mem_union_left _ (terminal hp)⟩⟩

private theorem compress (hD : D ⊆ B) (hB : ∀ a ∈ D, neighbors a ⊆ B)
    (hx : x ∈ B) (hT : T ⊆ D) (h : openPath Adj (fun z => z ∈ S ∪ T) x y) :
    initial D B S T x y := by
  have exterior {a : Site} (ha : a ∈ S ∪ T) (hd : a ∉ D) : a ∈ S :=
    (mem_union.mp ha).resolve_right fun h => hd (hT h)
  obtain ⟨ho,hp⟩ := h
  induction hp with
  | refl => exact ⟨x,⟨⟨hx,ho⟩,.refl⟩,.inl rfl⟩
  | @tail u v path e ih =>
    by_cases hd : u ∈ D ∨ v ∈ D
    · have hb : u ∈ B ∧ v ∈ B := by
        have hm := (mem_neighbors_iff_adj u v).mpr e.1
        rcases hd with hu | hv
        · exact ⟨hD hu,hB u hu hm⟩
        · exact ⟨hB v hv ((mem_neighbors_iff_adj _ _).mpr (adj_rev e.1)), hD hv⟩
      have hi := close_initial ih hb.1
      have he : shortcut D S u v := by rw [shortcut,ite_eq_left hd]; exact e.1
      exact ⟨v, ⟨hi.1,hi.2.tail ⟨he,hb.2,e.2⟩⟩, .inl rfl⟩
    · obtain ⟨hu,hv⟩ := not_or.mp hd
      have hv' := exterior e.2 hv
      obtain ⟨a,ha,rfl | ⟨had,_,hpath⟩⟩ := ih
      · exact ⟨a,ha,.inr ⟨hu,hv,exterior (terminal ha).2 hu,
          Relation.ReflTransGen.refl.tail ⟨e.1,hv'⟩⟩⟩
      · exact ⟨a,ha,.inr ⟨had,hv,hpath.1,hpath.2.tail ⟨e.1,hv'⟩⟩⟩

private theorem restore (h : collapsed D B S T x y) :
    openPath Adj (fun z => z ∈ S ∪ T) x y := by
  obtain ⟨hx,hp⟩ := h
  induction hp with
  | refl => exact ⟨hx.2,.refl⟩
  | @tail a b _ e ih =>
    have he := e.1
    unfold shortcut at he
    split at he
    · exact ⟨hx.2,ih.2.tail ⟨he,e.2.2⟩⟩
    · exact ⟨hx.2,ih.2.trans (Relation.ReflTransGen.mono
        (fun _ _ f => ⟨f.1,mem_union_left _ f.2⟩) _ _ he.2)⟩

/-- Collapse all outside excursions. The port set need not be a disk. -/
theorem interface_iff (hD : D ⊆ B) (hB : ∀ a ∈ D, neighbors a ⊆ B)
    (hx : x ∈ B) (hy : y ∈ B) (hT : T ⊆ D) :
    openPath Adj (fun z => z ∈ S ∪ T) x y ↔ collapsed D B S T x y :=
  ⟨fun h => close_initial (compress hD hB hx hT h) hy, restore⟩

open Classical in
/-- The finite relation contains the complete labelled exterior connectivity,
with no need for an enumeration of the unbounded exterior. -/
def exteriorPairs (U S : Finset Site) : Finset (Site × Site) :=
  (U ×ˢ U).filter (fun e => openPath Adj (fun z => z ∈ S) e.1 e.2)

theorem mem_exteriorPairs {U S : Finset Site} {a b : Site} :
    (a,b) ∈ exteriorPairs U S ↔ (a ∈ U ∧ b ∈ U) ∧ openPath Adj (fun z => z ∈ S) a b := by
  classical
  rw [exteriorPairs,mem_filter,mem_product]

def reduced (D B : Finset Site) (R : Finset (Site × Site)) (T : Finset Site)
    (x y : Site) : Prop :=
  openPath (fun a b => if a ∈ D ∨ b ∈ D then Adj a b else (a,b) ∈ R)
    (fun z => z ∈ B ∧ ((z,z) ∈ R ∨ z ∈ T)) x y

private theorem transport {A A' : Site → Site → Prop} {o o' : Site → Prop}
    (hocc : ∀ z ∈ B, o z → o' z)
    (hedge : ∀ a ∈ B, ∀ b ∈ B, A a b → A' a b)
    (h : openPath A (fun z => z ∈ B ∧ o z) x y) :
    openPath A' (fun z => z ∈ B ∧ o' z) x y := by
  obtain ⟨hx,hp⟩ := h
  have hx' := hocc x hx.1 hx.2
  induction hp with
  | refl => exact ⟨⟨hx.1,hx'⟩,.refl⟩
  | @tail a b _ e ih =>
    exact ⟨ih.1,ih.2.tail ⟨hedge a (terminal ih).1 b e.2.1 e.1,
      e.2.1,hocc b e.2.1 e.2.2⟩⟩

theorem collapsed_iff_reduced (hS : Disjoint S D) :
    collapsed D B S T x y ↔ reduced D B (exteriorPairs (B \ D) S) T x y := by
  have hocc (z : Site) (hz : z ∈ B) :
      z ∈ S ∪ T ↔ (z,z) ∈ exteriorPairs (B \ D) S ∨ z ∈ T := by
    rw [mem_union,mem_exteriorPairs]
    apply or_congr_left
    constructor
    · intro hs
      have h := mem_sdiff.mpr ⟨hz,fun hd => disjoint_left.mp hS hs hd⟩
      exact ⟨⟨h,h⟩,hs,.refl⟩
    · exact fun h => h.2.1
  have hedge (a : Site) (ha : a ∈ B) (b : Site) (hb : b ∈ B) :
      shortcut D S a b ↔
      (if a ∈ D ∨ b ∈ D then Adj a b else (a,b) ∈ exteriorPairs (B \ D) S) := by
    by_cases hd : a ∈ D ∨ b ∈ D
    · simp [shortcut,hd]
    · obtain ⟨had,hbd⟩ := not_or.mp hd
      simp [shortcut,had,hbd,mem_exteriorPairs,ha,hb]
  exact ⟨transport (fun z hz => (hocc z hz).mp)
      (fun a ha b hb => (hedge a ha b hb).mp),
    transport (fun z hz => (hocc z hz).mpr)
      (fun a ha b hb => (hedge a ha b hb).mpr)⟩

theorem interface_reduced (hD : D ⊆ B) (hB : ∀ a ∈ D, neighbors a ⊆ B)
    (hx : x ∈ B) (hy : y ∈ B) (hS : Disjoint S D) (hT : T ⊆ D) :
    openPath Adj (fun z => z ∈ S ∪ T) x y ↔
      reduced D B (exteriorPairs (B \ D) S) T x y :=
  (interface_iff hD hB hx hy hT).trans (collapsed_iff_reduced hS)

/-- A partial equivalence relation on the ports. The diagonal describes
occupancy, and adjacent occupied ports must be in the same class. -/
structure ValidPairs (U : Finset Site) (R : Finset (Site × Site)) : Prop where
  inside : R ⊆ U ×ˢ U
  symm : ∀ a b, (a,b) ∈ R → (b,a) ∈ R
  trans : ∀ a b c, (a,b) ∈ R → (b,c) ∈ R → (a,c) ∈ R
  near : ∀ a b, Adj a b → (a,a) ∈ R → (b,b) ∈ R → (a,b) ∈ R

theorem reverse_open {o : Site → Prop} {a b : Site} (h : openPath Adj o a b) :
    openPath Adj o b a := by
  obtain ⟨ho,h⟩ := h
  induction h with
  | refl => exact ⟨ho,.refl⟩
  | @tail u v _ e ih =>
    have hr : Adj v u := (mem_neighbors_iff_adj v u).mp
      ((mem_neighbors_iff_adj _ _).mpr (adj_rev e.1))
    exact ⟨e.2,ih.2.head ⟨hr,ih.1⟩⟩

theorem valid_exterior (U S : Finset Site) : ValidPairs U (exteriorPairs U S) where
  inside := by
    rintro ⟨a,b⟩ h
    exact mem_product.mpr (mem_exteriorPairs.mp h).1
  symm := by
    intro a b h
    obtain ⟨⟨ha,hb⟩,hp⟩ := mem_exteriorPairs.mp h
    exact mem_exteriorPairs.mpr ⟨⟨hb,ha⟩,reverse_open hp⟩
  trans := by
    intro a b c h k
    obtain ⟨⟨ha,_⟩,hp⟩ := mem_exteriorPairs.mp h
    obtain ⟨⟨_,hc⟩,hq⟩ := mem_exteriorPairs.mp k
    exact mem_exteriorPairs.mpr ⟨⟨ha,hc⟩,hp.1,hp.2.trans hq.2⟩
  near := by
    intro a b e h k
    obtain ⟨⟨ha,_⟩,hp⟩ := mem_exteriorPairs.mp h
    obtain ⟨⟨hb,_⟩,hq⟩ := mem_exteriorPairs.mp k
    exact mem_exteriorPairs.mpr ⟨⟨ha,hb⟩,hp.1,.single ⟨e,hq.1⟩⟩

end
end V4.Planar
