import SquareSite.V4.Neighbor

namespace V4.Front
open Packed Net Route
set_option maxHeartbeats 850000

structure Relation where
  a : ℕ → Prop
  b : ℕ → Prop
  eq : ℕ → ℕ → Prop

def Relation.mark (R : Relation) (i : ℕ) := R.a i ∨ R.b i
def Relation.joint (R : Relation) (i j : ℕ) := R.eq i j ∨ R.mark i ∧ R.mark j

def Outer (k : ℕ) (p : ℕ → ℕ → Prop) :=
  ∀ x y z t, x<y → y<z → z<t → t<k → p x z → p y t → p x y

structure Admits (R : Relation) (k : ℕ) : Prop where
  refl : ∀ i<k, R.eq i i
  symm : ∀ i<k, ∀ j<k, R.eq i j → R.eq j i
  trans : ∀ i<k, ∀ j<k, ∀ t<k, R.eq i j → R.eq j t → R.eq i t
  tagA : ∀ i<k, R.a i → ∀ j<k, R.eq j i ↔ R.a j
  tagB : ∀ i<k, R.b i → ∀ j<k, R.eq j i ↔ R.b j
  separate : ∀ i<k, R.a i → ¬R.b i
  first : ∀ i<k, R.b i → ∃ j<i, R.a j
  normal : Outer k R.eq
  merged : Outer k R.joint

structure Reads (d : ListDB) (r k : ℕ) (R : Relation) : Prop where
  a : ∀ i<k, (d.A i).testBit r = true ↔ R.a i
  b : ∀ i<k, (d.B i).testBit r = true ↔ R.b i
  eq : ∀ i<k, ∀ j<k, (d.E i j).testBit r = true ↔ R.eq i j

variable {R : Relation} {d : ListDB} {r k n o i j : ℕ}

lemma Reads.mark (e : Reads d r k R) (hi : i<k) :
    (d.M i).testBit r = true ↔ R.mark i := by
  rw [ListDB.M,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true,e.a i hi,e.b i hi];rfl

lemma Reads.joint (e : Reads d r k R) (hi : i<k) (hj : j<k) :
    (d.U i j).testBit r = true ↔ R.joint i j := by
  rw [ListDB.U,Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
    Bool.and_eq_true,e.eq i hi j hj,e.mark hi,e.mark hj];rfl

lemma Reads.same (h : (d.breaks k).testBit (r+1) = false) :
    Reads d r k R ↔ Reads d (r+1) k R := by
  have e := sameOn _ _ _ h
  exact ⟨fun m => ⟨fun i hi => by rw [← (e i hi).1,m.a _ hi],
    fun i hi => by rw [← (e i hi).2.1,m.b _ hi],
    fun i hi j hj => by rw [← (e i hi).2.2 j hj,m.eq _ hi _ hj]⟩,
    fun m => ⟨fun i hi => by rw [(e i hi).1,m.a _ hi],
    fun i hi => by rw [(e i hi).2.1,m.b _ hi],
    fun i hi j hj => by rw [(e i hi).2.2 j hj,m.eq _ hi _ hj]⟩⟩

def Relation.toOld (R : Relation) (o i : ℕ) :=
  if o=0 then False else if o=1 then R.a i else if o=2 then R.b i else R.eq (o-3) i

structure Choice (R : Relation) (k o : ℕ) : Prop where
  a : o=1 ↔ R.a k
  b : o=2 ↔ R.b k
  mark : 3≤o → ¬R.mark (o-3)
  link : ∀ i<k, R.toOld o i ↔ R.eq i k

lemma Admits.pick (h : Admits R n) (hk : k<n) : ∃ o<k+3, Choice R k o := by
  by_cases a : R.a k
  · have b := h.separate k hk a
    exact ⟨1,by omega,by
      refine ⟨by simp [a],by simp [b],by omega,?_⟩
      intro i hi;simpa [Relation.toOld] using (h.tagA k hk a i (by omega)).symm⟩
  by_cases b : R.b k
  · exact ⟨2,by omega,by
      refine ⟨by simp [a],by simp [b],by omega,?_⟩
      intro i hi;simpa [Relation.toOld] using (h.tagB k hk b i (by omega)).symm⟩
  by_cases e : ∃ i<k, R.eq i k
  · obtain ⟨i,hi,p⟩ := e
    have f := h.symm i (by omega) k hk p
    refine ⟨i+3,by omega,⟨by simp [a],by simp [b],?_,?_⟩⟩
    · rw [Nat.add_sub_cancel]
      exact fun _ m => m.elim (fun z => a ((h.tagA i (by omega) z k hk).mp f))
        (fun z => b ((h.tagB i (by omega) z k hk).mp f))
    intro j hj
    have hjn : j<n := by omega
    have hin : i<n := by omega
    simp only [Relation.toOld,show i+3≠0 by omega,show i+3≠1 by omega,show i+3≠2 by omega,
      ite_false,Nat.add_sub_cancel]
    exact ⟨fun m => h.trans j hjn i hin k hk (h.symm i hin j hjn m) p,
      fun m => h.trans i hin k hk j hjn p (h.symm j hjn k hk m)⟩
  exact ⟨0,by omega,⟨by simp [a],by simp [b],by omega,fun i hi => by
    simp [Relation.toOld,show ¬R.eq i k from fun l => e ⟨_,hi,l⟩]⟩⟩

lemma Reads.similar (e : Reads d r k R) (ho : o<k+3) (hm : Choice R k o) (hi : i<k) :
    (d.similar o i).testBit r = true ↔ R.eq i k := by
  rw [← hm.link i hi,ListDB.similar,Relation.toOld]
  simp only [Nat.beq_eq]
  split
  · simp
  split
  · exact e.a i hi
  split
  · exact e.b i hi
  exact e.eq _ (by omega) _ hi

lemma Reads.joins (e : Reads d r k R) (ho : o<k+3) (hm : Choice R k o) (hi : i<k)
    (x : Admits R n) (hk : k<n) :
    (if Nat.beq o 1 || Nat.beq o 2 then d.M i else d.similar o i).testBit r = true ↔ R.joint i k := by
  have f : (Nat.beq o 1 || Nat.beq o 2)=true ↔ R.mark k := by
    rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq,hm.a,hm.b];rfl
  by_cases m : R.mark k
  · rw [ite_eq_left (f.mpr m),e.mark hi,Relation.joint]
    refine ⟨fun g => .inr ⟨g,m⟩,?_⟩
    rintro (g|g)
    · exact m.elim (fun a => .inl ((x.tagA k hk a i (by omega)).mp g))
        (fun b => .inr ((x.tagB k hk b i (by omega)).mp g))
    exact g.1
  rw [ite_eq_right (fun y => m (f.mp y)),e.similar ho hm hi,Relation.joint]
  simp [m]

end V4.Front
