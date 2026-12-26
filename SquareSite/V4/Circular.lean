import SquareSite.V4.Octagon
open SquareSite Finset
namespace V4.Front
open Planar
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {x : Site} {o i j k l : ℕ} {S : Finset Site} {E : Site → Site → Prop}

def Cycle (a b c d : Port) := a<b ∧ b<c ∧ c<d ∨ b<c ∧ c<d ∧ d<a ∨
  c<d ∧ d<a ∧ a<b ∨ d<a ∧ a<b ∧ b<c

lemma cycle_slots (ij : i<j) (jk : j<k) (kl : k<l) (hl : l<16) :
    Cycle (slotP o i) (slotP o j) (slotP o k) (slotP o l) ∨
    Cycle (slotP o l) (slotP o k) (slotP o j) (slotP o i) := by
  simp only [Cycle,Fin.lt_def,slotP,portAt]
  split <;> omega

structure Coherent (E : Site → Site → Prop) : Prop where
  symm : ∀ {a b}, E a b → E b a
  trans : ∀ {a b c}, E a b → E b c → E a c

lemma path_coherent (S : Finset Site) : Coherent (Path S) :=
  ⟨fun e => path_rev e,fun a b => path_chain a b⟩

lemma Coherent.join (h : Coherent E) (u v : Site) : Coherent (Planar.joined E u v) := by
  have t (a b) (e : E a b) (g : attached E u v b) : attached E u v a :=
    g.imp (h.trans e) (h.trans e)
  constructor
  · intro a b f
    exact f.imp h.symm And.symm
  intro a b c f g
  rcases f with f|f <;> rcases g with g|g
  · exact .inl (h.trans f g)
  · exact .inr ⟨t _ _ f g.1,g.2⟩
  · exact .inr ⟨f.1,t _ _ (h.symm g) f.2⟩
  exact .inr ⟨f.1,g.2⟩

def Around (E : Site → Site → Prop) (x : Site) :=
  ∀ a b c d : Port, a<b → b<c → c<d →
    E (allPorts x a) (allPorts x c) → E (allPorts x b) (allPorts x d) →
    E (allPorts x a) (allPorts x b)

lemma Coherent.circular (h : Coherent E) (nc : Around E x) {a b c d : Port} (p : Cycle a b c d)
    (ac : E (allPorts x a) (allPorts x c)) (bd : E (allPorts x b) (allPorts x d)) :
    E (allPorts x a) (allPorts x b) := by
  rcases p with ⟨ab,bc,cd⟩|⟨bc,cd,da⟩|⟨cd,da,ab⟩|⟨da,ab,bc⟩
  · exact nc a b c d ab bc cd ac bd
  · exact h.trans ac (h.symm (nc b c d a bc cd da bd (h.symm ac)))
  · exact h.trans ac (h.trans (nc c d a b cd da ab (h.symm ac) (h.symm bd)) (h.symm bd))
  exact h.trans (h.symm (nc d a b c da ab bc (h.symm bd) ac)) (h.symm bd)

lemma Coherent.order (h : Coherent E) (nc : Around E x) (o : ℕ) :
    Outer 16 (fun i j => E (face x o i) (face x o j)) := by
  intro i j k l ij jk kl hl ac bd
  rcases cycle_slots (o:=o) ij jk kl hl with u|u
  · exact h.circular nc u ac bd
  have z := h.circular nc u (h.symm bd) (h.symm ac)
  exact h.trans ac (h.trans (h.symm z) (h.symm bd))

lemma around_path (hs : Disjoint S (window x)) : Around (Path S) x := by
  have z := sh_disjoint (-x) hs
  rw [← sh_shape x,sh_neg] at z
  intro a b c d ab bc cd g h
  unfold allPorts at *
  have e (p q : Port) : Path (Planar.shift (-x) S) (port p) (port q) ↔
      Path S (x+port p) (x+port q) := by
    simpa only [sh_pos] using sh_path_iff x (S:=Planar.shift (-x) S) (a:=port p) (b:=port q)
  exact (e _ _).mp (noncrossing z a b c d ab bc cd ((e _ _).mpr g) ((e _ _).mpr h))

lemma around_join {a b : Site}
    (nc : NC (Planar.joined (Path (Planar.shift (-x) S)) (-x+a) (-x+b))) :
    Around (Planar.joined (Path S) a b) x := by
  intro u v w t uv vw wt g h
  exact (join_shift _).mp (nc _ _ _ _ uv vw wt ((join_shift x).mpr g) ((join_shift x).mpr h))

lemma around_flip {a b : Site} (h : Around (Planar.joined E a b) x) :
    Around (Planar.joined E b a) x := by
  have e : Planar.joined E b a = Planar.joined E a b := by
    funext u v
    exact propext (or_congr Iff.rfl (and_congr or_comm or_comm))
  rw [e];exact h

end
end V4.Front
