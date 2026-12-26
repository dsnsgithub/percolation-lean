import SquareSite.V4.Physical
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Planar Net Packed
noncomputable section
set_option maxHeartbeats 1300000

structure Rules where
  i : ℕ
  j : ℕ
  D : Sheet
  wf : Table
  b : Book
  k : Step
  s : ℕ
  z : ℝ
  time : z ∈ Set.Icc (0:ℝ) 1
  panel : s<58
  segment : k.Valid
  index : Index D
  cap : Capped b
  blank : b 0=0
  small : ∀ d, name D d < 200102
  edge : EdgePrice D b k s z
  win : WindowPrice D wf b k s z
  cover : Tiled (atN wf)

namespace Rules
variable (r : Rules) {x y : Site} {d : Board} {S T : Finset Site}

def F := crossing r.i r.j
def p := prob r.k r.z
def speed := velo r.k r.s r.z
def billAt (x : Site) (d : Board) := fee r.b r.s r.z (isA x) (name r.D d)
def quoteAt (x y : Site) (S : Finset Site) := r.billAt x (frame r.i r.j S (upright x y))
def chargeAt (x y : Site) (S : Finset Site) := r.speed x * cost r.i r.j r.p x y S
def difference (x y : Site) (S : Finset Site) := (r.quoteAt x y S-r.chargeAt x y S)/4
def transfer (x y : Site) (S : Finset Site) :=
  if isA x then r.difference x y S else -r.difference y x S

open Classical in
def field : V4.Field := fun x y S =>
  if Adj x y ∧ overlap x y ⊆ rect r.i r.j then r.transfer x y (S \ overlap x y) else 0

lemma read (a : View r.i r.j S x y d) (w : Known r.D d) : r.quoteAt x y S=r.billAt x d := by
  let e := frame r.i r.j S (upright x y)
  have g : Faces x y e.pt := upright_ok a.face.adj
  have t := (same_name r.index a.valid w a.face g ⟨a.wall,a.left,a.right⟩).2
  unfold quoteAt billAt
  rw [t]

lemma quoted (a : View r.i r.j S x y d) (w : Known r.D d) (hx : isA x=true)
    (h : overlap x y⊆rect r.i r.j) (o : Disjoint S (overlap x y)) :
    r.quoteAt x y S + r.quoteAt y x S ≤ r.chargeAt x y S + r.chargeAt y x S := by
  have hy : isA y=false := by
    have f := adj_other a.face.adj
    cases e : isA y <;> simp_all
  have v := r.edge d a.valid w r.p (fun i hi => Faces.rates a.face hx hi)
  obtain ⟨u,t⟩ := center_in a.face.adj
  rw [a.expected h o a.face.home.1 (b:=y) rfl u,
    a.expected h o a.face.home.2 (overlap_comm y x) t] at v
  rw [r.read a w,r.read a.flip (w.flip r.index a.valid)]
  simp only [chargeAt,speed,velo,drive,billAt,hx,hy,ite_true,Bool.false_eq_true,ite_false]
  exact v

lemma regular : Regular r.p := by
  obtain ⟨u,v,_⟩ := joined.range r.segment.1 r.segment.2 r.time
  exact rates_regular u v

lemma size (x y : Site) (S) : |r.difference x y S|≤1 := by
  have b : |r.quoteAt x y S| ≤ 1 := fee_size r.cap r.panel r.time _ (r.small _)
  have e : |r.speed x| ≤ 2 := by
    have g : r.k.path.slope r.z ∈ Set.Icc (0:ℝ) 2 :=
      (joined.range r.segment.1 r.segment.2 r.time).2.2
    obtain ⟨g,u⟩ := g
    simp only [speed,velo,drive,driftSign]
    apply abs_le.mpr
    split_ifs <;> constructor <;> linarith
  have v := cost_size r.regular r.i r.j x y S
  have u : |r.chargeAt x y S|≤2 := by
    rw [chargeAt,abs_mul,abs_of_nonneg v.1]
    simpa using mul_le_mul e v.2 v.1 (by norm_num : (0:ℝ)≤2)
  rw [difference,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith [abs_sub (r.quoteAt x y S) (r.chargeAt x y S),b]

lemma silent (a : Adj x y) (h : overlap x y ⊆ rect r.i r.j) (o : Disjoint S (overlap x y))
    (q : Quiet r.i r.j S (overlap x y)) : r.difference x y S=0 := by
  let d := frame r.i r.j S (upright x y)
  have e : View r.i r.j S x y d := ⟨rfl,rfl,rfl,upright_ok a⟩
  have off : ¬d.live Net.H := fun g => e.off g (q (e.on_full g h))
  have z : r.quoteAt x y S=0 := by
    change fee _ _ _ _ (name r.D d) = _
    rw [r.index.inactive off,fee_empty r.blank]
  rw [difference,z,chargeAt,q.zero_cost o a];ring

lemma silent_pair (a : Adj x y) (h : overlap x y ⊆ rect r.i r.j) (o : Disjoint S (overlap x y))
    (q : Quiet r.i r.j S (overlap x y)) : r.transfer x y S=0 := by
  have e := r.silent a h o q
  rw [overlap_comm] at h o q
  simp [transfer,e,r.silent (adj_rev a) h o q]

lemma eval_field (a : Adj x y) (h : overlap x y ⊆ rect r.i r.j) (S) :
    r.field x y S=r.transfer x y (S \ overlap x y) := by
  rw [field,ite_eq_left ⟨a,h⟩]

lemma swap (x y : Site) (S) : r.field x y S = -r.field y x S := by
  have iff : Adj x y ↔ Adj y x := ⟨adj_rev,adj_rev⟩
  by_cases a : Adj x y ∧ overlap x y ⊆ rect r.i r.j
  · have b := adj_other a.1
    rw [r.eval_field a.1 a.2,r.eval_field (adj_rev a.1) (by rw [overlap_comm];exact a.2),overlap_comm x y]
    cases h : isA x <;> cases g : isA y <;> simp_all [transfer]
  have n : ¬(Adj y x ∧ overlap y x ⊆ rect r.i r.j) := by rwa [← iff,overlap_comm y x]
  simp [field,a,n]

lemma outside (b : ¬Adj x y) (S) : r.field x y S=0 := by simp [field,b]

end Rules
end
end V4.Front
