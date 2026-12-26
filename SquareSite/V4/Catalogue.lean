import SquareSite.V4.Extension
namespace V4.Front
open Packed Net Route
set_option maxHeartbeats 500000
variable {R : Relation} {d b : ListDB} {r k n m o i j : ℕ} {p : Plan}

lemma tests (h : allOf d n = true) (hk : k<n) (ho : o<k+3) : d.check k o=true := by
  have g : d.each k (k+3)=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [allOf,Bool.and_eq_true] at h
      by_cases e : k=n
      · subst n;exact h.1
      exact ih h.2 (by omega)
  generalize k+3 = u at g ho
  induction u with
  | zero => omega
  | succ u ih =>
    rw [ListDB.each,Bool.and_eq_true] at g
    by_cases e : o=u
    · subst u;exact g.1
    exact ih g.2 (by omega)

lemma extend_to (h : allOf d n = true) (pos : 0<d.n) (x : Admits R n) (hk : k≤n) :
    ∃ r, r<d.n ∧ Reads d r k R := by
  induction k with
  | zero => exact ⟨0,pos,by constructor <;> intros <;> omega⟩
  | succ k ih =>
    obtain ⟨r,hr,e⟩ := ih (by omega)
    obtain ⟨o,ho,hm⟩ := x.pick (k:=k) hk
    have t := tests h hk ho
    unfold ListDB.check at t
    obtain ⟨u,hu,f,g⟩ := cover_hit t (fun _ y => allow_size y) (fun _ y => exact_size y)
      (fun i => Reads d i k R) (fun _ => Reads.same) e (e.allowed hr ho hm x hk)
    exact ⟨u,hu,f.longer hu ho hm x hk g⟩

def Exhaustive (d : ListDB) (k : ℕ) :=
  ∀ R : Relation, Admits R k → (∃ i<k, R.a i) → (∃ i<k, R.b i) →
    ∃ r, r<d.n ∧ Reads d r k R

lemma all_patterns (h : allOf d n = true) (pos : 0<d.n) (hn : n≤12)
    (t : Trim d b n p) : Exhaustive b n := by
  rintro R x ⟨i,hi,a⟩ ⟨j,hj,c⟩
  obtain ⟨r,hr,e⟩ := extend_to h pos x (le_refl n)
  have need : (d.active n).testBit r = true := by
    rw [ListDB.active,Nat.land_eq,Nat.land_eq,Nat.testBit_and,Nat.testBit_and,
      Bool.and_eq_true,Bool.and_eq_true,ListDB.ones,mask_bit,decide_eq_true hr,any_bit,any_bit]
    exact ⟨rfl,⟨i,hi,(e.a i hi).mpr a⟩,j,hj,(e.b j hj).mpr c⟩
  obtain ⟨u,hu,_,f⟩ := Checked.hit t need
  change u<b.n at hu
  refine ⟨u,hu,?_,?_,?_⟩
  · intro i hi
    exact (iff_of_eq (congrArg (· = true) (f i (by omega)))).trans (e.a i hi)
  · intro i hi
    exact (iff_of_eq (congrArg (· = true) (f (12+i) (by omega)))).trans (e.b i hi)
  intro i hi j hj
  refine Iff.trans ?_ (e.eq i hi j hj)
  by_cases l : i=j
  · subst j;rw [diag _ _ _ hu,diag _ _ _ hr]
  simp only [ListDB.E,Nat.beq_eq,l,ite_false]
  split <;> rw [f _ (by omega)]

end V4.Front
#print axioms V4.Front.all_patterns
