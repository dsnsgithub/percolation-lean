import SquareSite.V4.Interface
import SquareSite.Duality.Exclusion

/-!
A finite constraint on a partial equivalence relation on exterior ports.
Join two ports in one outside component, and return by a chord of the
window. The resulting closed walk has a mod-two winding number on dual
faces. Across the boundary of the window the number changes precisely at
the two chosen contacts. All four faces incident to any port of another
open component have one common value throughout that component.
-/

open SquareSite SquareSite.Comparison SquareSite.Duality Finset
namespace V4.Planar.Parity
noncomputable section
set_option maxHeartbeats 1600000
abbrev Test := Site → Site → Bool

/-- Mod-two integration of edge tests along a walk. -/
structure Arc (x y : Site) where
  val : Test → Bool
  linear : ∀ f g, val (fun u v => xor (f u v) (g u v)) = xor (val f) (val g)
  grad : ∀ (f : Test) (g : Site → Bool), (∀ u v, Adj u v → f u v = xor (g u) (g v)) →
    val f = xor (g x) (g y)

variable {x y z : Site}

def Arc.join (s : Arc x y) (t : Arc y z) : Arc x z where
  val f := xor (s.val f) (t.val f)
  linear f g := by
    rw [s.linear,t.linear]
    cases s.val f <;> cases s.val g <;> cases t.val f <;> cases t.val g <;> rfl
  grad f g h := by
    rw [s.grad f g h,t.grad f g h]
    cases g x <;> cases g y <;> cases g z <;> rfl

def step (e : Adj x y) : Arc x y where
  val f := f x y
  linear _ _ := rfl
  grad _ _ h := h x y e

theorem arc_of_path {o : Site → Prop} (h : openPath Adj o x y)
    (K : Site → Prop) (hK : ∀ z, openPath Adj o x z → K z) :
    ∃ s : Arc x y, ∀ f : Test, (∀ u v, K u → K v → f u v = false) → s.val f = false := by
  obtain ⟨hx,h⟩ := h
  induction h with
  | refl => exact ⟨⟨fun _ => false,fun _ _ => rfl,fun _ g _ => (Bool.xor_self (g x)).symm⟩,
      fun _ _ => rfl⟩
  | @tail u v hp e ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s.join (step e.1), fun f hf => ?_⟩
    change xor (s.val f) (f u v) = false
    rw [hs f hf, hf u v (hK _ ⟨hx,hp⟩) (hK _ ⟨hx,hp.tail e⟩)]
    rfl

def face (s : Arc x x) (z : Site) := s.val (cross z.1 z.2)

theorem acrossH (s : Arc x x) (a b : ℤ) :
    xor (face s (a,b-1)) (face s (a,b)) = s.val (hedge a b) := by
  have he : cross a (b-1) = fun u v => xor (cross a b u v) (hedge a b u v) := by
    funext u v
    simpa using cross_split a (b-1) u v
  simp only [face,he,s.linear]
  cases s.val (cross a b) <;> cases s.val (hedge a b) <;> rfl

theorem acrossV (s : Arc x x) (a b : ℤ) :
    xor (face s (a-1,b)) (face s (a,b)) = s.val (vedge a b) := by
  have e := s.grad (fun u v => xor (xor (cross (a-1) b u v) (cross a b u v)) (vedge a b u v))
    (fun u => decide (u.1 = a ∧ b < u.2)) (fun u v huv => by
      simpa using shift_identity (a-1) b ((mem_neighbors_iff_adj _ _).mpr huv))
  rw [s.linear,s.linear,Bool.xor_self] at e
  simp only [face]
  revert e
  cases s.val (cross (a-1) b) <;> cases s.val (cross a b) <;> cases s.val (vedge a b) <;> decide

def flat (h : Site → Bool) (z : Site) : Prop :=
  h (z.1-1,z.2) = h z ∧ h (z.1,z.2-1) = h z ∧ h (z.1-1,z.2-1) = h z

private theorem cancel {a b : Bool} (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem flat_of_off (s : Arc x x) (z : Site)
    (ho : ∀ f : Test, (∀ u v, f u v = true → u = z ∨ v = z) → s.val f = false) :
    flat (face s) z := by
  obtain ⟨a,b⟩ := z
  have hv := cancel ((acrossV s a b).trans (ho _ (fun _ _ h => (vedge_ends h).1)))
  have hh := cancel ((acrossH s a b).trans (ho _ (fun _ _ h => (hedge_ends h).1)))
  have hl := cancel ((acrossH s (a-1) b).trans (ho _
    (fun _ _ h => by simpa using (hedge_ends h).2)))
  exact ⟨hv,hh,hl.trans hv⟩

theorem step_eq {h : Site → Bool} {u v : Site} (hu : flat h u) (hv : flat h v)
    (e : Adj u v) : h u = h v := by
  have hm := (mem_neighbors_iff_adj _ _).mpr e
  simp only [neighbors,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · simpa using hv.1
  · exact hu.1.symm
  · simpa using hv.2.1
  · exact hu.2.1.symm

private theorem closed_avoids {S : Finset Site} {a b d : Site} {h : Site → Bool}
    (hf : ∀ z ∈ S, ¬openPath Adj (fun t => t ∈ S) a z → flat h z)
    (hn : ¬openPath Adj (fun t => t ∈ S) a b) (hp : openPath Adj (fun t => t ∈ S) b d) :
    flat h b ∧ h b = h d := by
  suffices q : d ∈ S ∧ ¬openPath Adj (fun t => t ∈ S) a d ∧ h b = h d from
    ⟨hf b hp.1 hn,q.2.2⟩
  obtain ⟨hb,hp⟩ := hp
  induction hp with
  | refl => exact ⟨hb,hn,rfl⟩
  | @tail u v _ e ih =>
    have hn' : ¬openPath Adj (fun t => t ∈ S) a v := by
      intro h'
      have hr : Adj v u := (mem_neighbors_iff_adj v u).mp
        ((mem_neighbors_iff_adj _ _).mpr (adj_rev e.1))
      exact ih.2.1 ⟨h'.1,h'.2.tail ⟨hr,ih.1⟩⟩
    exact ⟨e.2,hn',ih.2.2.trans (step_eq (hf _ ih.1 ih.2.1) (hf _ e.2 hn') e.1)⟩


private theorem terminal {o : Site → Prop} {a b : Site} (h : openPath Adj o a b) : o b := by
  obtain ⟨ha,hp⟩ := h
  cases hp with
  | refl => exact ha
  | tail _ e => exact e.2

/-- Integrate facesAt the walk formed by the two paths and the two contacts.
No simplicity assumption on either path is needed. -/
private theorem loop {D S : Finset Site} (hS : Disjoint S D)
    {a c p q : Site} (h : openPath Adj (fun z => z ∈ S) a c)
    (epa : Adj p a) (ecq : Adj c q) (k : openPath Adj (fun z => z ∈ D) q p) :
    ∃ s : Arc a a,
      (∀ f : Test, (∀ u v, f u v = true → (u ∈ D ↔ v ∉ D)) →
        s.val f = xor (f c q) (f p a)) ∧
      ∀ z ∈ S, ¬openPath Adj (fun t => t ∈ S) a z → flat (face s) z := by
  let K := openPath Adj (fun z => z ∈ S) a
  obtain ⟨s,hs⟩ := arc_of_path h K (fun _ h => h)
  obtain ⟨t,ht⟩ := arc_of_path k (fun z => z ∈ D) (fun _ h => terminal h)
  have ext (z : Site) (hz : K z) : z ∉ D := disjoint_left.mp hS (terminal hz)
  have ha : K a := ⟨h.1,.refl⟩
  refine ⟨(s.join (step ecq)).join (t.join (step epa)),?_,?_⟩
  · intro f hf
    have a₀ : s.val f = false := hs f (by
      intro u v hu hv
      cases he : f u v
      · rfl
      · exact (ext u hu ((hf u v he).mpr (ext v hv))).elim)
    have b₀ : t.val f = false := ht f (by
      intro u v hu hv
      cases he : f u v
      · rfl
      · exact ((hf u v he).mp hu hv).elim)
    simp only [Arc.join,step,a₀,b₀,Bool.false_xor]
  · intro z hz hn
    apply flat_of_off
    intro f hf
    have vanish {u v : Site} (hu : u ≠ z) (hv : v ≠ z) : f u v = false := by
      cases he : f u v
      · rfl
      · exact ((hf u v he).elim hu hv).elim
    have hn₁ (u : Site) (hu : K u) : u ≠ z := fun he => hn (he ▸ hu)
    have hn₂ (u : Site) (hu : u ∈ D) : u ≠ z :=
      fun he => disjoint_left.mp hS hz (he ▸ hu)
    have a₀ := hs f (fun u v hu hv => vanish (hn₁ u hu) (hn₁ v hv))
    have b₀ := ht f (fun u v hu hv => vanish (hn₂ u hu) (hn₂ v hv))
    have c₀ := vanish (hn₁ c h) (hn₂ q k.1)
    have d₀ := vanish (hn₂ p (terminal k)) (hn₁ a ha)
    simp only [Arc.join,step,a₀,b₀,c₀,d₀,Bool.false_xor]

/-- Faces are labelled by their lower left corner. -/
def facesAt (z : Site) : Finset Site :=
  {z,(z.1-1,z.2),(z.1,z.2-1),(z.1-1,z.2-1)}

def cells (U : Finset Site) := U.biUnion facesAt

def bit (W : Finset Site) (z : Site) := decide (z ∈ W)

def straddles (D U : Finset Site) (z t : Site) := (z ∈ D ∧ t ∈ U) ∨ (z ∈ U ∧ t ∈ D)

/-- All masks and vertices in this test are confined to the window, the
exterior ports and their incident dual faces. The two equations toggle the
boundary colours exactly at the two chosen contacts. -/
def Separated (D U : Finset Site) (R : Finset (Site × Site)) : Prop :=
  ∀ a c, (a,c) ∈ R → ∀ p ∈ D, ∀ q ∈ D, Adj p a → Adj c q →
  openPath Adj (fun z => z ∈ D) q p →
  ∃ W ⊆ cells U,
    (∀ x y : ℤ, straddles D U (x,y) (x+1,y) →
      xor (bit W (x,y-1)) (bit W (x,y)) = xor (hedge x y c q) (hedge x y p a)) ∧
    (∀ x y : ℤ, straddles D U (x,y) (x,y+1) →
      xor (bit W (x-1,y)) (bit W (x,y)) = xor (vedge x y c q) (vedge x y p a)) ∧
    (∀ b d, (b,d) ∈ R → (a,b) ∉ R → flat (bit W) b ∧ bit W b = bit W d)

private theorem edge_split {D U : Finset Site} (hU : Disjoint U D)
    {u v e g : Site} (h : straddles D U e g) (he : u = e ∨ v = e) (hg : u = g ∨ v = g) :
    u ∈ D ↔ v ∉ D := by
  have ne : e ≠ g := by
    rintro rfl
    rcases h with h | h
    · exact disjoint_left.mp hU h.2 h.1
    · exact disjoint_left.mp hU h.1 h.2
  have h₁ : (e ∈ D ∧ g ∉ D) ∨ (e ∉ D ∧ g ∈ D) :=
    h.imp (fun h => ⟨h.1,disjoint_left.mp hU h.2⟩) (fun h => ⟨disjoint_left.mp hU h.1,h.2⟩)
  grind

theorem separated {D S : Finset Site} (U : Finset Site) (hS : Disjoint S D)
    (hU : Disjoint U D) : Separated D U (exteriorPairs U S) := by
  intro a c hac p _ q _ epa ecq hk
  obtain ⟨⟨ha,_⟩,hp⟩ := mem_exteriorPairs.mp hac
  obtain ⟨s,hs,hflat⟩ := loop hS hp epa ecq hk
  let W := (cells U).filter fun z => face s z = true
  have bit_eq (z : Site) (hz : z ∈ U) (w : Site) (hw : w ∈ facesAt z) : bit W w = face s w := by
    have hmem : w ∈ cells U := mem_biUnion.mpr ⟨z,hz,hw⟩
    simp [bit,W,hmem]
  have eq (z : Site) (hz : z ∈ U) : bit W z = face s z :=
    bit_eq z hz z (mem_insert_self _ _)
  refine ⟨W,filter_subset _ _,?_,?_,?_⟩
  · intro x y h
    have e := (acrossH s x y).trans (hs _ (fun _ _ he =>
      edge_split hU h (hedge_ends he).1 (hedge_ends he).2))
    rcases h with h | h
    · rw [bit_eq _ h.2 _ (by simp [facesAt]),bit_eq _ h.2 _ (by simp [facesAt])]
      exact e
    · rw [bit_eq _ h.1 _ (by simp [facesAt]),eq _ h.1]
      exact e
  · intro x y h
    have e := (acrossV s x y).trans (hs _ (fun _ _ he =>
      edge_split hU h (vedge_ends he).1 (vedge_ends he).2))
    rcases h with h | h
    · rw [bit_eq _ h.2 _ (by simp [facesAt]),bit_eq _ h.2 _ (by simp [facesAt])]
      exact e
    · rw [bit_eq _ h.1 _ (by simp [facesAt]),eq _ h.1]
      exact e
  · intro b d hbd hn
    obtain ⟨⟨hb,hd⟩,h⟩ := mem_exteriorPairs.mp hbd
    have hn' : ¬openPath Adj (fun t => t ∈ S) a b :=
      fun k => hn (mem_exteriorPairs.mpr ⟨⟨ha,hb⟩,k⟩)
    obtain ⟨hf,he⟩ := closed_avoids hflat hn' h
    rw [flat,bit_eq _ hb _ (by simp [facesAt]),bit_eq _ hb (b.1,b.2-1) (by simp [facesAt]),
      bit_eq _ hb (b.1-1,b.2-1) (by simp [facesAt]),eq _ hb,eq _ hd]
    exact ⟨hf,he⟩

end
end V4.Planar.Parity
