import SquareSite.V4.Parity
import SquareSite.V4.Local

/-! The 20 primal boundary edges of the 21-site window, in cyclic order.
The four duplicated diagonal exterior contacts each give one port.
Every crossing of two exterior chords forces a common open component. -/

open SquareSite SquareSite.Comparison SquareSite.Duality Finset
namespace V4.Planar
open Parity
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def shape : Finset Site := window (0,0)

structure Sector where
  outer : Site
  inner : Site
  start : Site
  horiz : Bool
  base : Site

def edge : ℕ → Sector
  | 0 => ⟨(3,0),(2,0),(2,-1),true,(2,0)⟩
  | 1 => ⟨(3,1),(2,1),(2,0),true,(2,1)⟩
  | 2 => ⟨(2,2),(2,1),(2,1),false,(2,1)⟩
  | 3 => ⟨(2,2),(1,2),(1,1),true,(1,2)⟩
  | 4 => ⟨(1,3),(1,2),(1,2),false,(1,2)⟩
  | 5 => ⟨(0,3),(0,2),(0,2),false,(0,2)⟩
  | 6 => ⟨(-1,3),(-1,2),(-1,2),false,(-1,2)⟩
  | 7 => ⟨(-2,2),(-1,2),(-2,2),true,(-2,2)⟩
  | 8 => ⟨(-2,2),(-2,1),(-2,1),false,(-2,1)⟩
  | 9 => ⟨(-3,1),(-2,1),(-3,1),true,(-3,1)⟩
  | 10 => ⟨(-3,0),(-2,0),(-3,0),true,(-3,0)⟩
  | 11 => ⟨(-3,-1),(-2,-1),(-3,-1),true,(-3,-1)⟩
  | 12 => ⟨(-2,-2),(-2,-1),(-3,-2),false,(-2,-2)⟩
  | 13 => ⟨(-2,-2),(-1,-2),(-2,-2),true,(-2,-2)⟩
  | 14 => ⟨(-1,-3),(-1,-2),(-2,-3),false,(-1,-3)⟩
  | 15 => ⟨(0,-3),(0,-2),(-1,-3),false,(0,-3)⟩
  | 16 => ⟨(1,-3),(1,-2),(0,-3),false,(1,-3)⟩
  | 17 => ⟨(2,-2),(1,-2),(1,-3),true,(1,-2)⟩
  | 18 => ⟨(2,-2),(2,-1),(1,-2),false,(2,-2)⟩
  | 19 => ⟨(3,-1),(2,-1),(2,-2),true,(2,-1)⟩
  | _ => ⟨(3,0),(2,0),(2,-1),true,(2,0)⟩

def sectors : List ℕ := [0,1,2,4,5,6,7,9,10,11,12,14,15,16,17,19]
def ring : List Site := sectors.map fun i => (edge i).outer
theorem ring_values :
    ring = [(3,0),(3,1),(2,2),(1,3),(0,3),(-1,3),(-2,2),(-3,1),
      (-3,0),(-3,-1),(-2,-2),(-1,-3),(0,-3),(1,-3),(2,-2),(3,-1)] := by decide +kernel

def Sector.test (e : Sector) :=
  if e.horiz then hedge e.base.1 e.base.2 else vedge e.base.1 e.base.2

def Sector.rightEnd (e : Sector) : Site :=
  if e.horiz then (e.base.1+1,e.base.2) else (e.base.1,e.base.2+1)

def Sector.prevFace (e : Sector) : Site :=
  if e.horiz then (e.base.1,e.base.2-1) else (e.base.1-1,e.base.2)

def inward (z : Site) : Site :=
  if z.1 = 0 then (0,z.2 - z.2.sign) else (z.1 - z.1.sign,z.2)

abbrev linked (D : Finset Site) (u v : Site) :=
  u ∈ D ∧ v ∈ D ∧ (u = v ∨ v ∈ neighbors u)

abbrev equalPair (a b u v : Site) :=
  (a = u ∧ b = v) ∨ (a = v ∧ b = u)

abbrev good (n : ℕ) :=
  let e := edge n
  e.outer ∉ shape ∧ e.outer ∈ neighbors e.inner ∧
  e.start ∈ facesAt e.outer ∧
  equalPair e.base e.rightEnd e.inner e.outer ∧
  equalPair e.start (edge (n+1)).start e.prevFace e.base ∧
  linked (shape) e.inner (inward e.inner) ∧
  linked (shape) (inward e.inner) (inward (inward e.inner)) ∧
  linked (shape) (inward (inward e.inner)) (0,0)

theorem geometry : ∀ n : Fin 20, good n.val := by decide +kernel

theorem single_edge : ∀ n k : Fin 20,
    (edge n.val).test (edge k.val).outer (edge k.val).inner = decide (n.val = k.val) ∧
    (edge n.val).test (edge k.val).inner (edge k.val).outer = decide (n.val = k.val) := by
  decide +kernel

theorem increasing : ∀ j k : Fin (sectors).length,
    (sectors)[j.val] < 20 ∧
    (j.val < k.val → (sectors)[j.val] < (sectors)[k.val]) := by
  decide +kernel


def touches : Finset Site := (range 20).image (fun n => (edge n).outer)
theorem touches_def : touches = (range 20).image (fun n => (edge n).outer) := rfl

variable {i j k l : ℕ}

theorem in_touches (hi : i < 20) : (edge i).outer ∈ touches := by
  rw [touches_def]
  exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

theorem touches_disjoint : Disjoint (touches) (shape) := by
  apply disjoint_left.mpr
  intro z hz
  rw [touches_def] at hz
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  exact (geometry ⟨n,mem_range.mp hn⟩).1

private theorem path_step {D : Finset Site} {u v : Site} (h : linked D u v) :
    openPath Adj (fun z => z ∈ D) u v := by
  refine ⟨h.1,?_⟩
  rcases h.2.2 with rfl | e
  · exact .refl
  · exact .single ⟨(mem_neighbors_iff_adj _ _).mp e,h.2.1⟩

private theorem inward_path (hi : i < 20) :
    openPath Adj (fun z => z ∈ shape) (edge i).inner (0,0) := by
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃⟩ := geometry ⟨i,hi⟩
  exact ⟨h₁.1,(path_step h₁).2.trans ((path_step h₂).2.trans (path_step h₃).2)⟩

private theorem swap {f : Site → Bool} {x y a b : Site} (h : equalPair x y a b) :
    xor (f x) (f y) = xor (f a) (f b) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · cases f x <;> cases f y <;> rfl

theorem facesAt_flat {f : Site → Bool} {x : Site} (h : flat f x) (z : Site) (hz : z ∈ facesAt x) :
    f z = f x := by
  simp only [facesAt,mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- The chord between sectors i and k induces exactly two changes of
the parity bit on the entire 20-step contour. -/
theorem two_flips {R : Finset (Site × Site)} (h : Separated (shape) (touches) R)
    (hi : i < 20) (hk : k < 20) (hik : ((edge i).outer,(edge k).outer) ∈ R) :
    ∃ f : Site → Bool,
      (∀ n < 20, xor (f (edge n).start) (f (edge (n+1)).start) =
        xor (decide (n=k)) (decide (n=i))) ∧
      ∀ b d, (b,d) ∈ R → ((edge i).outer,b) ∉ R → flat f b ∧ f b = f d := by
  have ei := (geometry ⟨i,hi⟩).2.1
  have ek := (geometry ⟨k,hk⟩).2.1
  have qi := inward_path hi
  have qk := inward_path hk
  obtain ⟨W,_,hH,hV,hf⟩ := h _ _ hik _ qi.1 _ qk.1
    ((mem_neighbors_iff_adj _ _).mp ei)
    ((mem_neighbors_iff_adj _ _).mp ((mem_neighbors_iff_adj _ _).mpr (adj_rev ((mem_neighbors_iff_adj _ _).mp ek))))
    ⟨qk.1,qk.2.trans (reverse_open qi).2⟩
  refine ⟨bit W,?_,hf⟩
  intro n hn
  obtain ⟨_,_,_,hpair,hface,t,_⟩ := geometry ⟨n,hn⟩
  have hu := in_touches hn
  let e := edge n
  have ht : straddles (shape) (touches) e.base e.rightEnd := by
    change equalPair e.base e.rightEnd e.inner e.outer at hpair
    rcases hpair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]; exact Or.inl ⟨t.1,hu⟩
    · rw [h₁,h₂]; exact Or.inr ⟨hu,t.1⟩
  refine (swap (f := bit W) hface).trans ?_
  have h₁ := (single_edge ⟨n,hn⟩ ⟨k,hk⟩).1
  have h₂ := (single_edge ⟨n,hn⟩ ⟨i,hi⟩).2
  refine Eq.trans ?_ (congrArg₂ xor h₁ h₂)
  change xor (bit W e.prevFace) (bit W e.base) =
    xor (e.test (edge k).outer (edge k).inner) (e.test (edge i).inner (edge i).outer)
  cases he : e.horiz
  · simp only [Sector.rightEnd,he,Bool.false_eq_true,ite_false] at ht
    simpa only [Sector.prevFace,Sector.test,he,Bool.false_eq_true,ite_false] using hV _ _ ht
  · simp only [Sector.rightEnd,he,ite_true] at ht
    simpa only [Sector.prevFace,Sector.test,he,ite_true] using hH _ _ ht

private theorem xor_cancel {a b : Bool} (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem const_interval {g : ℕ → Bool} {a b : ℕ} (hab : a ≤ b)
    (step : ∀ n, a ≤ n → n < b → g n = g (n+1)) : g a = g b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    · exact (ih (by omega) (fun n h h' => step n h (by omega))).trans (step b (by omega) (by omega))

private theorem distinct (g : ℕ → Bool)
    (h : ∀ n < 20, xor (g n) (g (n+1)) = xor (decide (n=k)) (decide (n=i)))
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < 20) : g j ≠ g l := by
  have e₁ : g j = g k := const_interval hjk.le fun n hn hn' =>
    xor_cancel (by rw [h n (by omega)]; simp [show n ≠ k by omega,show n ≠ i by omega])
  have e₂ : g (k+1) = g l := const_interval hkl fun n hn hn' =>
    xor_cancel (by rw [h n (by omega)]; simp [show n ≠ k by omega,show n ≠ i by omega])
  intro e
  have ht := h k (by omega)
  rw [← e₁,e₂,e] at ht
  simp [show k ≠ i by omega] at ht

theorem order_forces_join {R : Finset (Site × Site)} (hr : ValidPairs (touches) R)
    (h : Separated (shape) (touches) R)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < 20)
    (hac : ((edge i).outer,(edge k).outer) ∈ R)
    (hbd : ((edge j).outer,(edge l).outer) ∈ R) :
    ((edge i).outer,(edge j).outer) ∈ R := by
  by_contra hn
  obtain ⟨f,hf,hc⟩ := two_flips h (by omega : i < 20) (by omega : k < 20) hac
  obtain ⟨hb,he⟩ := hc _ _ hbd hn
  have hd := (hc _ _ (hr.symm _ _ hbd) (fun h' => hn (hr.trans _ _ _ h' (hr.symm _ _ hbd)))).1
  apply distinct (fun n => f (edge n).start) hf hij hjk hkl hl
  exact (facesAt_flat hb _ (geometry ⟨j,by omega⟩).2.2.1).trans
    (he.trans (facesAt_flat hd _ (geometry ⟨l,hl⟩).2.2.1).symm)



abbrev Port := Fin 16
def port (i : Port) : Site := (edge sectors[i.val]).outer

def NC (R : Site → Site → Prop) : Prop :=
  ∀ a b c d : Port, a < b → b < c → c < d →
    R (port a) (port c) → R (port b) (port d) → R (port a) (port b)

theorem port_set : touches = univ.image port := by decide +kernel

theorem port_mem (i : Port) : port i ∈ touches :=
  port_set.symm ▸ mem_image_of_mem port (mem_univ i)

theorem noncrossing {S : Finset Site} (h : Disjoint S shape) :
    NC (openPath Adj (fun z => z ∈ S)) := by
  intro a b c d ab bc cd u v
  have sep := separated touches h touches_disjoint
  have r := valid_exterior touches S
  have hi (t : Port) := (increasing t t).1
  have pair (s t : Port) (e : openPath Adj (fun z => z ∈ S) (port s) (port t)) :
      (port s,port t) ∈ exteriorPairs touches S :=
    mem_exteriorPairs.mpr ⟨⟨port_mem s,port_mem t⟩,e⟩
  have e := order_forces_join r sep
    ((increasing a b).2 ab) ((increasing b c).2 bc) ((increasing c d).2 cd)
    (hi d) (pair a c u) (pair b d v)
  exact (mem_exteriorPairs.mp e).2

end
end V4.Planar
