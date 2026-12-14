import SquareSite.V4.Shield
import SquareSite.V4.Marks
import SquareSite.V4.Embedding
import Mathlib.Data.Int.Interval

/-! Centered rectangles, nested events and a deterministic barrier rule.
Horizontal trimming is justified by clipping paths, including paths that
go backwards. Both ends of the path have to be open. -/
open SquareSite SquareSite.Comparison Finset
namespace V4
noncomputable section

def slab (x : ℤ) (r : ℕ) := Finset.Icc (x-r) (x+r)
def rect (i j : ℕ) : Finset Site := slab 0 i ×ˢ slab 0 j
def around (x : Site) (r : ℕ) : Finset Site := slab x.1 r ×ˢ slab x.2 r
def screen (x : Site) : Finset Site := (around x 3).filter fun v => isA v = false

@[simp] theorem mem_slab {a b : ℤ} {r : ℕ} : a ∈ slab b r ↔ b-r ≤ a ∧ a ≤ b+r :=
  Finset.mem_Icc
@[simp] theorem mem_rect {a : Site} {i j : ℕ} :
    a ∈ rect i j ↔ -(i:ℤ) ≤ a.1 ∧ a.1 ≤ (i:ℤ) ∧ -(j:ℤ) ≤ a.2 ∧ a.2 ≤ (j:ℤ) := by
  simp [rect,and_assoc]
@[simp] theorem mem_around {x v : Site} {r : ℕ} :
    v ∈ around x r ↔ x.1-r ≤ v.1 ∧ v.1 ≤ x.1+r ∧ x.2-r ≤ v.2 ∧ v.2 ≤ x.2+r := by
  simp [around,and_assoc]

@[simp] theorem card_slab (b : ℤ) (r : ℕ) : (slab b r).card = 2*r+1 := by
  rw [slab,Int.card_Icc]
  omega

@[simp] theorem card_around (x : Site) (r : ℕ) : (around x r).card = (2*r+1)^2 := by
  rw [around,card_product,card_slab,card_slab,pow_two]

theorem around_mono (x : Site) {r s : ℕ} (h : r ≤ s) : around x r ⊆ around x s := by
  intro w hw
  simp only [mem_around] at hw ⊢
  omega

theorem around_swap {x v : Site} {r : ℕ} : v ∈ around x r ↔ x ∈ around v r := by
  simp only [mem_around]
  omega

theorem around_center (x : Site) (r : ℕ) : x ∈ around x r := by
  rw [mem_around]
  omega

theorem adj_bound {a b : Site} (h : Adj a b) : b ∈ around a 1 := by
  have k := (mem_neighbors_iff_adj _ _).mpr h
  simp only [neighbors,mem_insert,mem_singleton,Prod.ext_iff] at k
  rw [mem_around]
  omega

theorem adj_rev {a b : Site} (h : Adj a b) : Adj b a := by
  unfold Adj at *
  simpa only [abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2] using h

theorem adj_other {a b : Site} (h : Adj a b) : isA a ≠ isA b := by
  have e := neighbor_flip h
  simp [isA]
  omega

theorem path_mono {P Q : Site → Prop} {a b : Site}
    (h : openPath Adj P a b) (f : ∀ w, P w → Q w) : openPath Adj Q a b :=
  ⟨f a h.1,Relation.ReflTransGen.mono (fun _ w e => ⟨e.1,f w e.2⟩) _ _ h.2⟩

theorem path_rev {P : Site → Prop} {a b : Site} (h : openPath Adj P a b) :
    openPath Adj P b a := by
  obtain ⟨ha,h⟩ := h
  induction h with
  | refl => exact ⟨ha,.refl⟩
  | @tail x y hxy e ih => exact ⟨e.2,ih.2.head ⟨adj_rev e.1,ih.1⟩⟩

/-- Retain only vertices that have some occupied neighbour. -/
theorem trim_isolated {P Q : Site → Prop} {a b : Site}
    (h : openPath Adj P a b) (hab : a ≠ b)
    (f : ∀ x y, Adj x y → P x → P y → Q x) :
    openPath Adj Q a b := by
  obtain ⟨ha,h⟩ := h
  suffices P b ∧ (a = b ∨ openPath Adj Q a b) from this.2.resolve_left hab
  clear hab
  induction h with
  | refl => exact ⟨ha,Or.inl rfl⟩
  | @tail x y _ e ih =>
    have hx := f x y e.1 ih.1 e.2
    have hy := f y x (adj_rev e.1) e.2 ih.1
    refine ⟨e.2,Or.inr ?_⟩
    rcases ih.2 with rfl|k
    · exact ⟨hx,.single ⟨e.1,hy⟩⟩
    · exact ⟨k.1,k.2.tail ⟨e.1,hy⟩⟩

theorem clip_path {P : Site → Prop} {a b : Site} (h : openPath Adj P a b)
    (X : Site → ℤ) (step : ∀ x y, Adj x y → X y ≤ X x + 1) (c : ℤ)
    (ha : X a ≤ c) (hb : c ≤ X b) :
    ∃ z, X z = c ∧ openPath Adj (fun w => P w ∧ X w ≤ c) a z := by
  obtain ⟨pa,h⟩ := h
  suffices ∃ z, (X z = c ∨ z = b) ∧ openPath Adj (fun w => P w ∧ X w ≤ c) a z ∧ X z ≤ c by
    obtain ⟨z,e,hz,t⟩ := this
    rcases e with e|rfl
    · exact ⟨z,e,hz⟩
    · exact ⟨z,le_antisymm t hb,hz⟩
  clear hb
  induction h with
  | refl => exact ⟨a,Or.inr rfl,⟨⟨pa,ha⟩,.refl⟩,ha⟩
  | @tail x y _ e ih =>
    obtain ⟨z,hz,k,t⟩ := ih
    by_cases hit : X z = c
    · exact ⟨z,Or.inl hit,k,t⟩
    · have eq := hz.resolve_left hit
      subst x
      have h' := step z y e.1
      have hy : X y ≤ c := by omega
      exact ⟨y,Or.inr rfl,⟨k.1,k.2.tail ⟨e.1,e.2,hy⟩⟩,hy⟩

def Cross (i j : ℕ) (S : Finset Site) : Prop :=
  ∃ a b : Site, a.1 = -(i:ℤ) ∧ b.1 = (i:ℤ) ∧
    openPath Adj (fun x => x ∈ S ∧ x ∈ rect i j) a b

def crossing (i j : ℕ) : Obs := indicatorObs (Cross i j)

variable {i j k : ℕ} {S T : Finset Site}

theorem cross_mono (h : S ⊆ T) (hs : Cross i j S) : Cross i j T := by
  obtain ⟨a,b,e,f,q⟩ := hs
  exact ⟨a,b,e,f,path_mono q fun _ u => ⟨h u.1,u.2⟩⟩

theorem cross_congr (h : ∀ w ∈ rect i j, w ∈ S ↔ w ∈ T) :
    Cross i j S ↔ Cross i j T := by
  have e : (fun w => w ∈ S ∧ w ∈ rect i j) = (fun w => w ∈ T ∧ w ∈ rect i j) := by
    funext w
    exact propext ⟨fun k => ⟨(h w k.2).mp k.1,k.2⟩,fun k => ⟨(h w k.2).mpr k.1,k.2⟩⟩
  unfold Cross
  rw [e]

theorem cross_vert (h : j ≤ k) (hs : Cross i j S) : Cross i k S := by
  obtain ⟨a,b,e,f,q⟩ := hs
  refine ⟨a,b,e,f,path_mono q fun w hw => ⟨hw.1,?_⟩⟩
  have h' := mem_rect.mp hw.2
  rw [mem_rect]
  omega

theorem cross_horiz (h : k ≤ i) (hs : Cross i j S) : Cross k j S := by
  obtain ⟨a,b,e,f,q⟩ := hs
  obtain ⟨z,hz,t⟩ := clip_path q Prod.fst (fun _ _ u => (mem_around.mp (adj_bound u)).2.1)
    (k:ℤ) (by omega) (by omega)
  obtain ⟨w,hw,u⟩ := clip_path (path_rev t) (fun v => -v.1)
    (fun x y g => by have := mem_around.mp (adj_bound g); omega)
    (k:ℤ) (by omega) (by omega)
  refine ⟨w,z,by omega,hz,path_mono (path_rev u) ?_⟩
  intro v hv
  refine ⟨hv.1.1.1,?_⟩
  simp only [mem_rect] at hv ⊢
  omega

theorem indicator_le {P Q : Finset Site → Prop} (h : P S → Q T) :
    indicatorObs P S ≤ indicatorObs Q T := by
  unfold indicatorObs
  split
  · next hp => simp [h hp]
  · split <;> norm_num

theorem crossing_mono (i j : ℕ) : Monotone (crossing i j) :=
  fun _ _ h => indicator_le (cross_mono h)

theorem crossing_outside {x : Site} (hx : x ∉ rect i j) (S : Finset Site) :
    crossing i j (insert x S) = crossing i j S := by
  have h : Cross i j (insert x S) ↔ Cross i j S := cross_congr (fun w hw => by
    have e : w ≠ x := fun eq => hx (eq ▸ hw)
    simp [e])
  exact le_antisymm (indicator_le h.mp) (indicator_le h.mpr)

/-- Closing every even neighbour shields the local square, even on the
outermost column of a rectangle of positive width. -/
theorem crossing_screen (hi : 0 < i) (j : ℕ) (x : Site) :
    Screens (crossing i j) (around x 2) (screen x) := by
  intro S
  apply indicator_le
  rintro ⟨a,b,e,f,h⟩
  have ne : a ≠ b := by rintro rfl; omega
  refine ⟨a,b,e,f,trim_isolated h ne ?_⟩
  intro u v uv hu hv
  have s := mem_sdiff.mp hu.1
  have t := mem_sdiff.mp hv.1
  have away : u ∉ around x 2 := by
    intro hux
    have y : isA u = true := by
      by_contra hn
      exact s.2 (mem_filter.mpr ⟨around_mono x (by decide : 2 ≤ 3) hux,
        Bool.eq_false_iff.mpr hn⟩)
    have g : isA v = false := Bool.eq_false_iff.mpr (y ▸ adj_other uv).symm
    refine t.2 (mem_filter.mpr ⟨?_,g⟩)
    have r := mem_around.mp (adj_bound uv)
    rw [mem_around] at hux ⊢
    omega
  exact ⟨mem_sdiff.mpr ⟨(mem_union.mp s.1).resolve_right
    (fun q => (mem_union.mp q).elim away s.2),away⟩,hu.2⟩

end
end V4
