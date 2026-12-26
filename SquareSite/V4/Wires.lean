import SquareSite.V4.Contour
import SquareSite.V4.Cross

/-! Realize the two terminals by columns of actual lattice sites. A second
configuration joins the columns above the board with a gap to spare. -/

open SquareSite SquareSite.Comparison Finset
namespace V4.Planar
noncomputable section
abbrev Path (S : Finset Site) := openPath Adj (fun z => z ∈ S)
def west (i : ℕ) : ℤ := -(i:ℤ)-1
def east (i : ℕ) : ℤ := (i:ℤ)+1
def col (j : ℕ) (k : ℤ) : Finset Site := {k} ×ˢ slab 0 j
def wired (i j : ℕ) (S : Finset Site) :=
  (S ∩ rect i j) ∪ (col j (west i) ∪ col j (east i))
def extra (i j : ℕ) : Finset Site :=
  (slab 0 (i+1) ×ˢ {(j:ℤ)+2}) ∪ {(west i,(j:ℤ)+1),(east i,(j:ℤ)+1)}
def L (i : ℕ) : Site := (west i,0)
def R (i : ℕ) : Site := (east i,0)

variable {i j : ℕ} {S T : Finset Site} {a b x : Site}

lemma line_forward (f : ℤ → Site) (step : ∀ a, Adj (f a) (f (a+1)))
    {a b : ℤ} (e : a ≤ b) (h : ∀ t, a ≤ t → t ≤ b → f t ∈ S) :
    Path S (f a) (f b) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b-a).toNat,by omega⟩
  clear e
  induction n with
  | zero => simp only [Nat.cast_zero,add_zero]; exact ⟨h a le_rfl (by omega),.refl⟩
  | succ n ih =>
    have k := ih fun t h₁ h₂ => h t h₁ (by omega)
    rw [Nat.cast_succ,← add_assoc]
    exact ⟨k.1,k.2.tail ⟨step _,h _ (by omega) (by omega)⟩⟩

lemma line_in (f : ℤ → Site) (step : ∀ a, Adj (f a) (f (a+1)))
    {a b lo hi : ℤ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (h : ∀ t, lo ≤ t → t ≤ hi → f t ∈ S) : Path S (f a) (f b) := by
  rcases le_total a b with k|k
  · exact line_forward f step k fun _ u v => h _ (ha.1.trans u) (v.trans hb.2)
  · exact path_rev (line_forward f step k fun _ u v => h _ (hb.1.trans u) (v.trans ha.2))

@[simp] lemma mem_col {u : Site} {k : ℤ} :
    u ∈ col j k ↔ u.1 = k ∧ -(j:ℤ) ≤ u.2 ∧ u.2 ≤ j := by
  simp only [col,mem_product,mem_singleton,mem_slab,zero_add,zero_sub]

lemma col_path {k : ℤ} (hk : k = west i ∨ k = east i) (h : a ∈ col j k) :
    Path (wired i j S) (k,0) a := by
  obtain ⟨x,y⟩ := a
  obtain ⟨rfl,h₁,h₂⟩ := mem_col.mp h
  apply line_in (fun t => (x,t)) _ (lo:=-(j:ℤ)) (hi:=j) (by omega) ⟨h₁,h₂⟩
  · intro t u v
    simp only [wired,mem_union,mem_col]
    exact Or.inr (hk.imp (fun a => ⟨a,u,v⟩) fun a => ⟨a,u,v⟩)
  · intro t
    simp [Adj]

lemma posts (i j : ℕ) (S : Finset Site) :
    L i ∈ wired i j S ∧ R i ∈ wired i j S := by
  simp [L,R,wired]

lemma to_wire (h : Cross i j S) : Path (wired i j S) (L i) (R i) := by
  obtain ⟨a,b,ha,hb,p⟩ := h
  let u : Site := (west i,a.2)
  let v : Site := (east i,b.2)
  have pa := mem_rect.mp p.1.2
  have pb := mem_rect.mp (path_rev p).1.2
  have hl : Path (wired i j S) (L i) u :=
    col_path (Or.inl rfl) (mem_col.mpr ⟨rfl,pa.2.2⟩)
  have hr : Path (wired i j S) (R i) v :=
    col_path (Or.inr rfl) (mem_col.mpr ⟨rfl,pb.2.2⟩)
  have q : Path (wired i j S) a b := path_mono p fun _ h => mem_union_left _ (mem_inter.mpr h)
  have au : Adj u a := by simp [u,west,Adj,ha,show -(i:ℤ) - 1 + i = -1 by omega]
  have bv : Adj b v := by simp [v,east,Adj,hb]
  exact ⟨hl.1,((hl.2.tail ⟨au,q.1⟩).trans q.2).trans ((path_rev hr).2.head ⟨bv,(path_rev hr).1⟩)⟩

lemma of_wire (h : Path (wired i j S) (L i) (R i)) : Cross i j S := by
  obtain ⟨b,hb,q⟩ := clip_path h Prod.fst (fun _ _ e => (mem_around.mp (adj_bound e)).2.1)
    (i:ℤ) (by simp [L,west]; omega) (by simp [R,east])
  obtain ⟨a,ha,t⟩ := clip_path (path_rev q) (fun z => -z.1)
    (fun _ _ e => by have := mem_around.mp (adj_bound e); omega)
    (i:ℤ) (by omega) (by simp [L,west])
  refine ⟨a,b,by omega,hb,path_mono (path_rev t) ?_⟩
  intro w hw
  have z := mem_union.mp hw.1.1
  apply mem_inter.mp
  apply z.resolve_right
  have h₁ := hw.1.2
  have h₂ := hw.2
  simp only [mem_union,mem_col,west,east]
  omega

lemma wired_union (h : T ⊆ rect i j) :
    wired i j (S ∪ T) = wired i j S ∪ T := by
  ext w
  have a : w ∈ T → w ∈ rect i j := fun e => h e
  simp only [wired,mem_union,mem_inter]
  tauto

theorem wired_iff (h : T ⊆ rect i j) :
    Cross i j (S ∪ T) ↔ Path (wired i j S ∪ T) (L i) (R i) := by
  rw [← wired_union h]
  exact ⟨to_wire,of_wire⟩

theorem extra_separate (i j : ℕ) : Disjoint (extra i j) (rect i j) := by
  apply disjoint_left.mpr
  intro x a b
  simp only [extra,mem_union,mem_product,mem_insert,mem_singleton,Prod.ext_iff,mem_rect] at a b
  omega

lemma wire_external (h : Disjoint S T) (ht : T ⊆ rect i j) :
    Disjoint (wired i j S) T := by
  apply disjoint_left.mpr
  intro w hw hw'
  have g := mem_rect.mp (ht hw')
  have z : w ∉ S := fun k => disjoint_left.mp h k hw'
  simp only [wired,mem_union,mem_inter,mem_col,west,east] at hw
  grind

lemma extra_adjacent (hu : a ∈ wired i j S) (hv : b ∈ extra i j) (e : Adj a b) :
    a ∈ col j (west i) ∨ a ∈ col j (east i) := by
  rcases mem_union.mp hu with h|h
  · have t := mem_rect.mp (mem_inter.mp h).2
    simp only [extra,mem_union,mem_insert,mem_singleton,mem_product,Prod.ext_iff,west,east] at hv
    have k := (mem_neighbors_iff_adj _ _).mpr e
    simp only [neighbors,mem_insert,mem_singleton,Prod.ext_iff] at k
    omega
  · exact mem_union.mp h

lemma leg {k : ℤ} (h : k = west i ∨ k = east i) :
    Path (wired i j S ∪ extra i j) (k,0) (k,(j:ℤ)+2) := by
  refine line_forward (fun y => (k,y)) (fun y => by simp [Adj]) (by omega) ?_
  intro y hy hz
  simp only [wired,extra,mem_union,mem_product,mem_insert,mem_singleton,Prod.ext_iff,
    col,mem_slab] 
  unfold west east at *
  omega

theorem bridge (i j : ℕ) (S : Finset Site) :
    Path (wired i j S ∪ extra i j) (L i) (R i) := by
  refine path_chain (leg (Or.inl rfl)) (path_chain ?_ (path_rev (leg (Or.inr rfl))))
  refine line_forward (fun x => (x,(j:ℤ)+2)) (fun x => by simp [Adj])
    (by unfold west east; omega) ?_
  intro t h₁ h₂
  apply mem_union_right
  apply mem_union_left
  exact mem_product.mpr ⟨mem_slab.mpr (by unfold west east at *; omega),mem_singleton_self _⟩

end
end V4.Planar
