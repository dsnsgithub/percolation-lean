import SquareSite.V4.Offers
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Net Planar Packed
noncomputable section
set_option maxHeartbeats 1000000
variable {x y : Site} {S T U V : Finset Site} {i j : ℕ}

lemma clear_part (S T : Finset Site) : Disjoint (S \ T) T :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

lemma Quiet.inside (q : Quiet i j S U) (e : Disjoint S U)
    (l : S⊆V) (h : V ⊆ S ∪ U) (u : T⊆U) : Quiet i j (V \ T) T := by
  intro z
  have t : S ⊆ V \ T := fun _ ha => mem_sdiff.mpr ⟨l ha,fun b => disjoint_left.mp e ha (u b)⟩
  exact cross_mono t (q (cross_mono (union_subset (sdiff_subset.trans h)
    (u.trans subset_union_right)) z))

lemma center_win (x : Site) : x∈window x := by
  rw [← sh_shape x]
  simpa using (in_shift (x:=x) (a:=0)).mpr (by decide +kernel : (0:Site)∈shape)

lemma sub_win (x y : Site) : overlap x y⊆window x := inter_subset_left

namespace Rules
variable (r : Rules)

lemma quiet_field (q : Quiet r.i r.j S U) (e : Disjoint S U)
    (l : S⊆V) (h : V ⊆ S ∪ U) (u : window x⊆U) (y : Site) : r.field x y V=0 := by
  by_cases a : Adj x y ∧ overlap x y ⊆ rect r.i r.j
  · rw [r.eval_field a.1 a.2]
    exact r.silent_pair a.1 a.2 (clear_part _ _) (q.inside e l h ((sub_win _ _).trans u))
  rw [field,ite_eq_right a]

lemma field_size (x y : Site) (S : Finset Site) : |r.field x y S| ≤ 1 := by
  unfold field transfer
  split_ifs <;> first | exact r.size _ _ _ | rw [abs_neg];exact r.size _ _ _ | norm_num

theorem balanced : Balanced r.F r.field := by
  refine ⟨r.swap,fun _ _ g => r.outside (fun a => g (adj_bound a)),?_⟩
  intro x y V
  let U := around x 2
  have f : V \ U ∪ U = V ∪ U := sdiff_union_self_eq_union
  by_cases q : Quiet r.i r.j (V \ U) U
  · have e := r.quiet_field q (clear_part _ _) sdiff_subset (by rw [f];exact subset_union_left)
      (show window x⊆U from filter_subset _ _) y
    rw [e,neg_nonpos,activity]
    exact sub_nonneg.mpr (crossing_mono _ _ (sdiff_subset.trans subset_union_left))
  have a : Cross r.i r.j (V∪U) ∧ ¬Cross r.i r.j (V \ U) := by
    unfold Quiet at q
    rw [f] at q
    exact not_imp.mp q
  have eq : activity (around x 2) r.F V=1 := by
    change crossing _ _ (V ∪ U)-crossing _ _ (V \ U)=_
    simp [crossing,indicatorObs,a.1,a.2]
  rw [eq];exact (abs_le.mp (r.field_size x y V)).1

def evaluate (x : Site) (S : Finset Site) :=
  mean (window x).toList r.p (fun T => score (rect r.i r.j) r.F r.speed r.field x (S∪T))

lemma quiet_win (q : Quiet r.i r.j S (window x)) (e : Disjoint S (window x)) :
    r.evaluate x S=0 := by
  refine Eq.trans (mean_congr _ _ (G:=fun _ => 0) ?_) (mean_const _ _ _)
  intro T ht
  rw [toList_toFinset] at ht
  have f (y : Site) := r.quiet_field q e (V:=S∪T) subset_union_left
    (union_subset_union (Subset.refl _) ht) (Subset.refl _) y
  rw [score,F,q.zero e ht (center_win x),sum_eq_zero (fun y _ => f y)]
  ring

end Rules
end
end V4.Front
