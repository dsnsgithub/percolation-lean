import SquareSite.V4.Expected
import SquareSite.V4.Readout
import SquareSite.V4.WindowValue

namespace V4.Net
open Packed Route Planar Finset
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {d : Board} {D : Sheet} {r i j s l a b : ℕ} {v : Vec} {p : Plan}

structure Index (D : Sheet) : Prop where
  pos : 0<D.n
  ascend : sorted D = true
  zero : firstEmpty D.graph = true
  mirrorX : ∃ p, orbit D flipX true p
  mirrorY : ∃ p, orbit D flipY false p
  built : Verified D H order

def Known (D : Sheet) (d : Board) := ∃ r, r<D.n ∧ Shows D.graph r H d

def name (D : Sheet) (d : Board) : ℕ :=
  if h : Known D d then label D.graph h.choose else 0

lemma Index.found (idx : Index D) (hr : r<D.n) (ok : Shows D.graph r H d) :
    name D d = label D.graph r := by
  have h : Known D d := ⟨r,hr,ok⟩
  rw [name,dite_eq_left h,unique_key idx.ascend h.choose_spec.1 hr (h.choose_spec.2.same ok)]

lemma Index.inactive (idx : Index D) (off : ¬d.live H) : name D d=0 := by
  have z := fun k hk => leading_zero (k:=k) idx.zero hk
  have e : Blank D.graph 0 := fun k hk => z k (by omega)
  rw [idx.found idx.pos (.inl (e.key off))]
  exact cell_zero fun i hi => z _ (by omega)

lemma Index.x (idx : Index D) (hr : r<D.n) (ok : Shows D.graph r H d) (z : d.Valid H) :
    name D (d.under flipX) = other D.graph r := by
  obtain ⟨p,h⟩ := idx.mirrorX
  obtain ⟨j,hj,q,e⟩ := h.move ok z isoX hr
  exact (idx.found hj q).trans e

lemma Index.y (idx : Index D) (hr : r<D.n) (ok : Shows D.graph r H d) (z : d.Valid H) :
    name D (d.under flipY) = label D.graph r := by
  obtain ⟨p,h⟩ := idx.mirrorY
  obtain ⟨j,hj,q,e⟩ := h.move ok z isoY hr
  exact (idx.found hj q).trans e

def Claims (b : Book) (f : ℕ → EdgeProg) (v : Vec) :=
  ∀ i<200192, ∃ c r, r<256 ∧ Secured b f c ∧ Binds v i c r

lemma transfer_bind {c : Claim} (x : Binds v i c r) (e : ∀ k<1764, (v k).testBit i = (D.labels k).testBit j) :
    Binds D.labels j c r := by
  refine ⟨?_,?_,fun k hk => ?_,fun k hk => ?_⟩
  · exact (cell_congr (fun i hi => e i (by omega))).symm.trans x.left
  · exact (cell_congr (fun i hi => e i (by omega))).symm.trans x.right
  · exact (cell_congr (fun i hi => e i (by omega))).symm.trans (x.low k hk)
  exact (cell_congr (fun i hi => e i (by omega))).symm.trans (x.high k hk)

lemma low_label (D : Sheet) (i : ℕ) : cell D.labels i 0 18 = label D.graph i := by
  refine num_congr (fun k hk => ?_)
  rw [Sheet.labels,stitch_small _ _ (by omega),zero_add]

lemma high_label (D : Sheet) (i : ℕ) : cell D.labels i 18 18 = other D.graph i := by
  refine num_congr (fun k hk => ?_)
  rw [Sheet.labels,stitch_small _ _ (by omega),← add_assoc]

lemma count_eq (D : Sheet) (i a b l : ℕ) :
    cell D.labels i (36+12*(72*l+(9*a+b))) 12 = tally D.counts i l a b := by
  refine num_congr (fun k hk => ?_)
  rw [Sheet.labels,add_assoc,stitch_large]

lemma assigned {book : Book} {f : ℕ → EdgeProg} (x : pairClaims D v p) (e : Claims book f v)
    (hi : i<D.n) : ∃ c r, r<256 ∧ Secured book f c ∧ Binds D.labels i c r := by
  obtain ⟨j,hj,h⟩ := Checked.fullHit x hi
  obtain ⟨c,r,hr,t,z⟩ := e j hj
  exact ⟨c,r,hr,t,transfer_bind z h⟩

lemma secured_bound {c : Claim} {book : Book} {f : ℕ → EdgeProg}
    (cap : Capped book) (h : Secured book f c) (hr : r<256) : pick c.a r<200102 := by
  obtain ⟨x,y,t⟩ := h
  rw [scanEdge,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at t
  rw [← t.1.1.1.1]
  exact Single.bound cap x hr

lemma total_value {k : Step} {z : ℝ} {x : Vec} {A : Bool}
    (e : ∀ a<8, ∀ b<9, x (9*a+b)=tally v i l a b) :
    pivotValue k z A x = total (k.p z A) (k.p z (!A)) 7 8 (tally v i l) := by
  rw [pivotValue,mix,show (72:ℕ)=8*9 from rfl,split_sum,total,average]
  refine sum_congr rfl (fun a ha => ?_)
  rw [average,sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have h := mem_range.mp hb
  rw [mul_comm a 9,e _ (mem_range.mp ha) _ h,Packed.mass,show (9*a+b)/9=a by omega,
    show (9*a+b)%9=b by omega]
  ring

end
end V4.Net
