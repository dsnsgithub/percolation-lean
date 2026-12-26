import SquareSite.V4.Contacts
open SquareSite Finset
namespace V4.Front
open Packed Net Route Planar
noncomputable section
open Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable {x : Site} {o i j k r : ℕ} {wf v : Vec} {f : ℕ → ℕ} {d : Board}

lemma Fence.find (g : Fence d x o v r k f) (z : d.Valid W) (h : d.live W)
    (nc : Around (Planar.joined (Path d.ext) d.l d.r) x) (cover : Accept wf v r k) :
    ∃ t<8, ∃ l<750907, Shows wf l W (d.under (act t)) := by
  have e := g.exterior z h.1
  have a : ∃ i<k, (actual d x o f).a i := by
    obtain ⟨i,hi,p⟩ := h.2.1
    obtain ⟨j,hj,_,q⟩ := (e.left _ hi).mp p
    exact ⟨_,hj,q⟩
  have b : ∃ i<k, (actual d x o f).b i := by
    obtain ⟨i,hi,p⟩ := h.2.2
    obtain ⟨j,hj,_,q⟩ := (e.right _ hi).mp p
    exact ⟨_,hj,q⟩
  by_cases p : ∀ i<k, (actual d x o f).b i → ∃ j < i, (actual d x o f).a j
  · exact cover d z _ (g.legal h.1 nc p) a b e
  have off : ¬d.rev.final := fun u => h.1 (Link.symm u)
  have t : ∀ i<k, (actual d.rev x o f).b i → ∃ j < i, (actual d.rev x o f).a j := by
    push Not at p
    obtain ⟨j,hj,q,w⟩ := p
    intro i _ l
    have y : j < i := by
      rcases lt_trichotomy i j with u|u|u
      · exact False.elim (w i u l)
      · subst i
        exact False.elim (h.1 (Link.of_path (path_chain (path_rev l) q)))
      exact u
    exact ⟨j,y,q⟩
  obtain ⟨t,ht,i,hi,u⟩ := cover d.rev z.rev _ (g.rev.legal off (around_flip nc) t)
    b a (g.rev.exterior z.rev off)
  exact ⟨t,ht,i,hi,(shows_rev (d:=d.under (act t))).mp u⟩

def portSafe (i : ℕ) : Port := ⟨i%16,by omega⟩
def occupiedWord (S : Finset Site) (x : Site) (i : ℕ) :=
  decide (allPorts x (portSafe i) ∈ S)
lemma occupied_bit (S : Finset Site) (x : Site) (o t : ℕ) :
    (num (occupiedWord S x) 16).testBit (portAt o t) = true ↔ face x o t ∈ S := by
  let p := occupiedWord S x
  have a : num (fun i => (num p 16).testBit i) 16=num p 16 :=
    num_eq (num_lt p 16) fun _ _ => rfl
  have b := num_inj a (port_bound o t)
  have e : portSafe (portAt o t) = slotP o t := Fin.ext (Nat.mod_eq_of_lt (port_bound o t))
  rw [show num (occupiedWord S x) 16=num p 16 from rfl,b]
  change decide (allPorts x (portSafe (portAt o t)) ∈ S) = true ↔ _
  rw [decide_eq_true_eq,e];rfl

lemma close_angles {a b : ℕ} (ha : a<8) (hb : b<8) :
    ∃ c<8, ∀ i<25, act a (act b i)=act c i := by
  have g : ∀ a b : Fin 8, ∃ c : Fin 8, ∀ i : Fin 25, act a.val (act b.val i.val)=act c.val i.val :=
    by decide +kernel
  obtain ⟨c,q⟩ := g ⟨_,ha⟩ ⟨_,hb⟩
  exact ⟨_,c.2,fun i hi => q ⟨_,hi⟩⟩

def Posed (x : Site) (d : Board) :=
  ∃ c<8, ∀ i, Has W i → d.pt i=base x (act c i)

theorem admit_window (h : Tiled wf) (hp : d.pt=base x)
    (hs : Disjoint d.ext (window x)) (z : d.Valid W)
    (live : d.live W) (nc : Around (Planar.joined (Path d.ext) d.l d.r) x) :
    ∃ a<8, ∃ b<8, ∃ l<750907, Shows wf l W ((d.under (act a)).under (act b)) ∧
      Posed x ((d.under (act a)).under (act b)) := by
  obtain ⟨o,ho,v,r,k,m,c,y⟩ := h.caseOf (num (occupiedWord d.ext x) 16) (num_lt _ _)
  let f := fun i => if hi : i<k then (m.core i hi).choose else 0
  have g : Fence (d.under (act o)) x o v r k f := by
    refine ⟨ho,fun i => congrFun hp _,hs,m,?_,?_⟩
    · intro t ht
      rw [y t ht,occupied_bit];rfl
    intro i hi
    dsimp only [f]
    rw [dite_eq_left hi]
    exact (m.core i hi).choose_spec
  have w := iso_act ho
  obtain ⟨b,hb,l,hl,t⟩ := g.find (w.valid z) (w.live.mpr live) nc c
  obtain ⟨a,ha,e⟩ := close_angles ho hb
  refine ⟨o,ho,b,hb,l,hl,t,a,ha,fun i hi => ?_⟩
  change d.pt (act o (act b i))=_
  rw [hp,e i hi.1]

end
end V4.Front
#print axioms V4.Front.admit_window
