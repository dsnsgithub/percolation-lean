import SquareSite.V4.EdgePrice
import SquareSite.V4.CompleteWindow

namespace V4.Net
open Packed Route Planar
noncomputable section
set_option maxHeartbeats 1100000
variable {D : Sheet} {wf y : Table} {d : Board} {p : Plan} {r k i j m : ℕ}

def Drop (d : Board) (q : ℕ) :=
  let a := d.take 2 (bit q 0)
  let b := a.take 1 (bit (q/2) 0)
  let c := b.take 3 (bit (q/4) 0)
  let e := c.take 5 (bit (q/8) 0)
  e.take 9 (bit (q/16) 0)
def rotated (d : Board) (k : ℕ) := d.under (fun i => turn i k)
def subboard (d : Board) (k : ℕ) := Drop (rotated d (k/32)) (k%32)

lemma rm0 : Delete W 15728618 2 := deleteCheck (by decide +kernel)
lemma rm1 : Delete 15728618 15728616 1 := deleteCheck (by decide +kernel)
lemma rm2 : Delete 15728616 15728608 3 := deleteCheck (by decide +kernel)
lemma rm3 : Delete 15728608 15728576 5 := deleteCheck (by decide +kernel)
lemma rm4 : Delete 15728576 H 9 := deleteCheck (by decide +kernel)
lemma back_H (i : ℕ) (hi : Has H i) : Has W i :=
  rm0.sub i (rm1.sub i (rm2.sub i (rm3.sub i (rm4.sub i hi))))

lemma do_five {g : Field} (h : Rep g r W d) (q : ℕ) : Rep (apply5 g q) r H (Drop d q) := by
  have z : ∀ g : Field, ∀ u i, g.take i (bit u 0) = g.advance u i := by
    intro g u i;simp [Field.take,bit,Field.advance]
  unfold apply5
  simp only [← z]
  exact ((((h.take rm0 _).take rm1 _).take rm2 _).take rm3 _).take rm4 _

lemma drop_rev (d : Board) (q : ℕ) : Drop d.rev q = (Drop d q).rev := by
  have e : ∀ (d : Board) (k : ℕ) (b : Bool), d.rev.take k b=(d.take k b).rev :=
    fun d k b => by cases b <;> rfl
  simp only [Drop,e]

lemma project_show (a : Shows (atN wf) r W d) (z : d.Valid W) (u : d.live W) (hr : r<750907)
    (hk : k<128) : Shows (project 750907 wf y k) r H (subboard d k) := by
  let p := fun i => turn i (k/32)
  have f : Iso W W p := isoT (by omega)
  let g := (raw (atN wf) p).expand (mask 750907)
  have eq : Same ((apply5 g (k%32)).out H) r (project 750907 wf y k) r := by
    intro i hi
    rw [project,requested,ite_eq_left (Nat.ble_eq_true_of_le (by omega))]
  apply eq.shows
  rcases a with a|a
  · exact (do_five (a.expand z u f hr) (k%32)).shows
  have t : Rep g r W (rotated d (k/32)).rev := a.expand z.rev ((Board.live_rev _ _).mpr u) f hr
  have e := (do_five t (k%32)).shows
  rw [drop_rev,shows_rev] at e
  exact e

def Maps (D : Sheet) (wf : Table) (y : ℕ → Table) :=
  ∀ k<128, ∃ p : Plan, Checked (full p D.n 750907) D.graph (project 750907 wf (y k) k) 693

def Priced (D : Sheet) (d : Board) (n : ℕ) := Known D d ∧ name D d=n

theorem Maps.identify {y : ℕ → Table} (a : Maps D wf y) (idx : Index D)
    (e : Shows (atN wf) r W d) (z : d.Valid W) (u : d.live W) (hr : r<750907) (hk : k<128) :
    Priced D (subboard d k) (cell (atN (y k)) r 0 18) := by
  obtain ⟨p,t⟩ := a k hk
  obtain ⟨i,hi,l⟩ := t.fullHit hr
  have g : Same (project 750907 wf (y k) k) r D.graph i :=
    fun j hj => (l j (by omega)).symm
  have ok := g.shows (project_show e z u hr hk)
  refine ⟨⟨i,hi,ok⟩,(idx.found hi ok).trans ?_⟩
  refine num_congr fun j hj => ?_
  rw [l _ (by omega),project,requested,ite_eq_right (by rw [Nat.ble_eq];omega),Nat.add_sub_cancel_left,
    zero_add]

end
end V4.Net
#print axioms V4.Net.Maps.identify
