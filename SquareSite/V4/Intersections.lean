import SquareSite.V4.Deck
import SquareSite.V4.Lazy
import SquareSite.V4.Layout

namespace V4.Front
open Packed Net Route
set_option maxHeartbeats 1000000
variable {v u a : Vec} {r k i j q : ℕ} {P : Product} {R : Relation} {d : Board}

def Hit (v : Vec) (r i x : ℕ) := (seen v i x).testBit r=true

structure Exterior (d : Board) (v : Vec) (r k : ℕ) (R : Relation) : Prop where
  off : ¬d.final
  left : ∀ x, Has W x → (d.A x ↔ ∃ i<k, Hit v r i x ∧ R.a i)
  right : ∀ x, Has W x → (d.B x ↔ ∃ i<k, Hit v r i x ∧ R.b i)
  ends : ∀ x y, Has W x → Has W y → x≠y → near x y ≠ true →
    (d.edge x y ↔ ∃ i<k, Hit v r i x ∧ ∃ j<k, Hit v r j y ∧ R.eq i j)

def Accept (wf v : Vec) (r k : ℕ) :=
  ∀ d : Board, d.Valid W → ∀ R, Admits R k → (∃ i<k, R.a i) → (∃ j<k, R.b j) →
    Exterior d v r k R → ∃ o<8, ∃ l<750907, Shows wf l W (d.under (act o))

lemma join_bit (u v : Vec) (k r : ℕ) :
    (joinAt k u v).testBit r = true ↔
      ∃ i<k, (u i).testBit r=true ∧ (v i).testBit r=true := by
  rw [joinAt,any_bit]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  split
  · rename_i h
    rw [Nat.beq_eq] at h
    simp [h]
  rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]

lemma fixed_apply {α : Type} (v : ℕ → α) (hi : i<25) : fixed v i=v i := by
  interval_cases i <;> rfl

lemma act_lt (hi : i<25) (ho : q<8) : act q i<25 := by
  have h : ∀ i : Fin 25, ∀ q : Fin 8, act q.val i.val < 25 := by decide +kernel
  exact h ⟨i,hi⟩ ⟨q,ho⟩

lemma iso_act (ho : q<8) : Iso W W (act q) := by
  interval_cases q <;> apply iso_of_check <;> decide +kernel

def position (P : Product) (i r : ℕ) := P.db.n*i+r

lemma combinedA (hi : i<2^P.depth) (hr : r<P.db.n) (e : Reads P.db r P.k R) (x : ℕ) :
    (P.combine.a x).testBit (position P i r) = true ↔ ∃ a<P.k, Hit P.layout (P.start+i) a x ∧ R.a a := by
  change (joinAt P.k (fun j => P.L j x) P.many.A).testBit _ = true ↔ _
  rw [join_bit]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  change (P.L j x).testBit _ = true ∧ (P.R j).testBit _ = true ↔ _
  rw [position,Product.L_bit hi hr,Product.R_bit hi hr]
  exact and_congr Iff.rfl (e.a _ hj)

lemma combinedB (hi : i<2^P.depth) (hr : r<P.db.n) (e : Reads P.db r P.k R) (x : ℕ) :
    (P.combine.b x).testBit (position P i r) = true ↔ ∃ a<P.k, Hit P.layout (P.start+i) a x ∧ R.b a := by
  change (joinAt P.k (fun j => P.L j x) P.many.B).testBit _ = true ↔ _
  rw [join_bit]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  change (P.L j x).testBit _ = true ∧ (P.R (12+j)).testBit _ = true ↔ _
  rw [position,Product.L_bit hi hr,Product.R_bit hi hr]
  exact and_congr Iff.rfl (e.b _ hj)

lemma combinedE (hi : i<2^P.depth) (hr : r<P.db.n) (e : Reads P.db r P.k R) (x y : ℕ) :
    (P.combine.e x y).testBit (position P i r) = true ↔
    ∃ a<P.k, Hit P.layout (P.start+i) a x ∧
      ∃ b<P.k, Hit P.layout (P.start+i) b y ∧ R.eq a b := by
  change (joinAt P.k (fun j => P.L j x)
    (fun j => joinAt P.k (fun l => P.L l y) (P.many.E j))).testBit _ = true ↔ _
  rw [join_bit,position]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [Product.L_bit hi hr,join_bit]
  refine and_congr Iff.rfl (exists_congr fun l => and_congr_right fun hl => ?_)
  rw [Product.L_bit hi hr,Product.E_bit hi hr]
  exact and_congr Iff.rfl (e.eq _ hj _ hl)

def result (P : Product) (a : Vec) := rotate (stable P.combine) a

lemma combined (hi : i<2^P.depth) (hr : r<P.db.n) (e : Reads P.db r P.k R)
    (valid : d.Valid W) (h : Exterior d P.layout (P.start+i) P.k R) (a : Vec) :
    Rep ((result P a).expand (mask P.many.n)) (position P i r) W
      (d.under (act (sel a (position P i r)))) := by
  let y := position P i r
  let o := sel a y
  have ho : o<8 := sel_lt _ _
  have u := iso_act ho
  have l (x) (hx : Has W x) : ((result P a).a x).testBit y = true ↔ d.A (act o x) := by
    change (steer a (fun j => fixed P.combine.a (act j x))).testBit y = true ↔ _
    rw [steer_bit,fixed_apply _ (act_lt hx.1 ho),combinedA hi hr e,h.left _ (u.into x hx)]
  have b (x) (hx : Has W x) : ((result P a).b x).testBit y = true ↔ d.B (act o x) := by
    change (steer a (fun j => fixed P.combine.b (act j x))).testBit y = true ↔ _
    rw [steer_bit,fixed_apply _ (act_lt hx.1 ho),combinedB hi hr e,h.right _ (u.into x hx)]
  refine ⟨iff_of_false (by change (0:ℕ).testBit _ ≠ true;simp) h.off,
    fun _ => l,fun _ => b,?_⟩
  intro _ x z hx hz ne _ _
  have ex := u.into x hx
  have ez := u.into z hz
  change (if near x z then mask P.many.n else Nat.lor ((result P a).e x z)
    ((result P a).within x z)).testBit y = true ↔ d.edge (act o x) (act o z)
  by_cases f : near x z=true
  · rw [ite_eq_left f,mask_bit,decide_eq_true (show y < P.many.n from Product.row_lt hi hr)]
    exact iff_of_true rfl (.inl (.inr ((valid.close _ _ ex ez).mp ((u.nearby x z hx hz).trans f))))
  have m : ((result P a).e x z).testBit y=true ↔ d.edge (act o x) (act o z) := by
    change (steer a (fun j => fixed (fun i => fixed (P.combine.e i)) (act j x) (act j z))).testBit y=true ↔ _
    rw [steer_bit,fixed_apply _ (act_lt hx.1 ho),fixed_apply _ (act_lt hz.1 ho),
      combinedE hi hr e,h.ends _ _ ex ez (fun g => ne (u.inj _ _ hx hz g))
        (fun g => f ((u.nearby x z hx hz).symm.trans g))]
  rw [ite_eq_right f,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true,m,Field.within,Nat.lor_eq,
    Nat.land_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,l x hx,l z hz,b x hx,b z hz]
  exact ⟨fun t => t.elim id valid.sameEdge,Or.inl⟩

end V4.Front
