import SquareSite.V4.Relabel
namespace V4.Net
open Packed Route Planar
noncomputable section
set_option maxHeartbeats 600000
variable {d : Board} {g : Field} {r s t k i j n : ℕ} {u v f : Vec} {D T : Sheet} {p : Plan}

def Board.take (d : Board) (j : ℕ) (op : Bool) := if op then d.put j else d
def Field.take (g : Field) (j : ℕ) (op : Bool) := if op then g.openAt j else g

lemma Rep.take (e : Rep g r s d) (z : Delete s t j) (op : Bool) :
    Rep (g.take j op) r t (d.take j op) := by
  cases op
  · exact e.sub z.sub
  exact e.grow z

lemma Board.Valid.take (e : d.Valid s) (z : Delete s t j) (op : Bool) :
    (d.take j op).Valid t := by
  cases op
  · exact e.restrict z.sub
  exact (e.put _).restrict z.sub

lemma Shows.step (m : Shows v r s d) (valid : d.Valid s) (z : Delete s t j)
    (hr : r<n) (op : Bool) :
    Shows ((((raw v idMap).expand (mask n)).take j op).out t) r t (d.take j op) := by
  by_cases e : d.live s
  · rcases m with m|m
    · have a : Rep ((raw v idMap).expand (mask n)) r s d := m.expand valid e (identity _) hr
      exact (a.take z op).shows
    have a : Rep ((raw v idMap).expand (mask n)) r s d.rev :=
      m.expand valid.rev ((Board.live_rev _ _).mpr e) (identity _) hr
    have l := (a.take z op).shows
    rw [show d.rev.take j op = (d.take j op).rev by cases op <;> rfl] at l
    exact shows_rev.mp l
  have a := (m.blank e).emptyA (identity s) (mask n)
  cases op
  · have h : EmptyA ((raw v idMap).expand (mask n)) r t := fun i hi => a i (z.sub i hi)
    exact .inl (h.blank.key (fun l => e (Board.live_mono z.sub l)))
  exact .inl ((a.grow z).blank.key (fun l => e (Board.live_before z.1 z.sub l)))

lemma stitch_small (u v : Vec) {k i : ℕ} (h : i<k) : stitch u v k i = u i := by
  rw [stitch,ite_eq_right (by rw [Nat.ble_eq];omega)]

lemma stitch_large (u v : Vec) (k i : ℕ) : stitch u v k (k+i) = v i := by
  rw [stitch,ite_eq_left (by rw [Nat.ble_eq];omega),Nat.add_sub_cancel_left]

def Equivalent (v : Vec) (r : ℕ) (u : Vec) (q : ℕ) :=
  ∀ k<1728, (v k).testBit r=(u k).testBit q

lemma Equivalent.tally_eq {q a b l : ℕ} (h : Equivalent v r u q) (hl : l<2) (ha : a<8) (hb : b<9) :
    tally v r l a b = tally u q l a b := cell_congr fun i hi => h i (by omega)

lemma transfer.next {op : Bool} (e : transfer D T t j op u p)
    (m : Shows D.graph r s d) (valid : d.Valid s) (z : Delete s t j) (hr : r<D.n) :
    ∃ q, q<T.n ∧ Shows T.graph q t (d.take j op) ∧ Equivalent u r T.counts q := by
  obtain ⟨q,hq,ok⟩ := Checked.fullHit e hr
  have l := m.step valid z hr op
  refine ⟨q,hq,Same.shows ?_ l,?_⟩
  · intro i hi
    have h := ok i (by omega)
    rw [Sheet.key,linkKey,stitch_small _ _ hi,stitch_small _ _ hi] at h
    exact h.symm
  intro k hk
  have h := ok (675+k) (by omega)
  rw [Sheet.key,linkKey,stitch_large,stitch_large] at h
  exact h.symm

def label (v : Vec) (i : ℕ) := cell v i 675 18
def other (v : Vec) (i : ℕ) := cell v i 693 18

lemma orbit.move {b : Bool} (h : orbit D f b p) (m : Shows D.graph r H d)
    (valid : d.Valid H) (z : Iso H H f) (hr : r<D.n) :
    ∃ q, q<D.n ∧ Shows D.graph q H (d.under f) ∧
      label D.graph q = (if b then other D.graph r else label D.graph r) := by
  obtain ⟨q,hq,ok⟩ := Checked.fullHit h hr
  refine ⟨q,hq,Same.shows ?_ (m.change valid z hr),?_⟩
  · intro i hi
    have a := ok i (by omega)
    rw [mirror,stitch_small _ _ hi] at a
    exact a.symm
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,label,other,cell] <;>
    refine num_congr (fun k hk => ?_) <;>
    rw [ok _ (by omega),mirror,stitch_large] <;>
    simp [Nat.ble_eq,show k≤17 by omega]

/-- The row transitions close on two adjacent central vertices. -/
inductive Verified : Sheet → ℕ → List ℕ → Prop where
  | base {d : Sheet} : complete d.graph d.counts 1728 = true → Verified d 135168 []
  | next {d t : Sheet} {s m j : ℕ} {x y : Vec} {a b : Plan} {l : List ℕ} : Delete s m j → StepOK d t m j x y a b →
      Verified t m l → Verified d s (j::l)

end
end V4.Net
