import SquareSite.V4.Rebate
import SquareSite.V4.Five
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Net Planar Packed
noncomputable section
set_option maxHeartbeats 900000
variable {x y : Site} {S T : Finset Site} {d : Board} {q : ℕ}

lemma remove_overlap (e : Disjoint S (overlap x y)) (ht : T⊆overlap x y) :
    (S∪T) \ overlap x y = S := by
  ext w
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun b => h.2 (ht b)),
    fun h => ⟨.inl h,fun z => disjoint_left.mp e h z⟩⟩

namespace Rules
variable (r : Rules)

def side (x y : Site) : Obs := fun S => r.speed x * diff x r.F S + 4*r.field x y S

lemma average_side (a : Adj x y) (h : overlap x y⊆rect r.i r.j)
    (e : Disjoint S (overlap x y)) :
    mean (overlap x y).toList r.p (fun T => r.side x y (S∪T)) =
      r.chargeAt x y S + 4*r.transfer x y S := by
  let G := fun T => diff x r.F (S∪T)
  have v := mean_add (overlap x y).toList r.p (fun T => r.speed x * G T)
    (fun _ => 4*r.transfer x y S)
  rw [mean_const,mean_scale] at v
  refine Eq.trans (mean_congr _ _ ?_) v
  intro T ht
  rw [toList_toFinset] at ht
  rw [side,r.eval_field a h,remove_overlap e ht]

lemma fair (v : View r.i r.j S x y d) (w : Known r.D d) (h : overlap x y⊆rect r.i r.j)
    (e : Disjoint S (overlap x y)) :
    r.billAt x d ≤ mean (overlap x y).toList r.p (fun T => r.side x y (S∪T)) := by
  rw [← r.read v w,r.average_side v.face.adj h e,transfer]
  split
  · unfold difference;ring_nf;exact le_rfl
  next hx =>
    have hy : isA y=true := by
      have b := adj_other v.face.adj
      cases u : isA x <;> cases t : isA y <;> simp_all
    rw [overlap_comm] at h e
    have g := r.quoted v.flip (w.flip r.index v.valid) hy h e
    unfold difference
    linarith only [g]

lemma after_drop (g : Posed x d) (b : d.Valid W)
    (l : SameExt d (frame r.i r.j S (base x))) (h : interior r.i r.j x)
    (hq : q<32) : View r.i r.j (S ∪ choice d q) x (d.pt 17) (Drop d q) := by
  rw [drop_augment]
  refine ⟨?_,l.left,l.right,g.face⟩
  change d.ext ∪ choice d q = _
  rw [l.sets,wired_union (((choice_sub g b hq).trans sdiff_subset).trans (inner_win h))]
  rfl

lemma win_side (g : Posed x d) (b : d.Valid W)
    (l : SameExt d (frame r.i r.j S (base x))) (h : interior r.i r.j x)
    (e : Disjoint S (window x)) (known : ∀ q<32, Known r.D (Drop d q)) :
    (∑ q ∈ range 32, weight r.k r.z (isA x) (bucket q) * r.billAt x (Drop d q)) ≤
      mean (window x).toList r.p (fun T => r.side x (d.pt 17) (S∪T)) := by
  have u := sub_win x (d.pt 17)
  rw [mean_split _ _ u,show r.p = prob r.k r.z from rfl,five_mean g b]
  apply sum_le_sum
  intro q hq
  have a := mem_range.mp hq
  have t := choice_sub g b a
  have f : Disjoint (S ∪ choice d q) (overlap x (d.pt 17)) :=
    disjoint_union_left.mpr ⟨e.mono_right u,disjoint_left.mpr fun _ c => (mem_sdiff.mp (t c)).2⟩
  have price := r.fair (r.after_drop g b l h a) (known q a) (u.trans (inner_win h)) f
  have nn : 0 ≤ weight r.k r.z (isA x) (bucket q) := by
    rw [← choice_mass g b a]
    exact mass_nonneg _ _ (fun y => ⟨le_trans (by norm_num) (r.regular.1 y).1,(r.regular.1 y).2⟩) _
  simp only [union_assoc] at price
  exact mul_le_mul_of_nonneg_left price nn

end Rules
end
end V4.Front
