import SquareSite.V4.Headings
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Net Planar Packed
noncomputable section
set_option maxHeartbeats 1000000
variable {i j m : ℕ} {x y : Site} {S T U : Finset Site} {d : Board} {ρ : Site → ℝ}

def frame (i j : ℕ) (S : Finset Site) (p : ℕ → Site) : Board :=
  ⟨wired i j S,L i,R i,p⟩

structure View (i j : ℕ) (S : Finset Site) (x y : Site) (d : Board) : Prop where
  wall : d.ext=wired i j S
  left : d.l=L i
  right : d.r=R i
  face : Faces x y d.pt

lemma View.flip (v : View i j S x y d) : View i j S y x (d.under flipX) :=
  ⟨v.wall,v.left,v.right,v.face.flip⟩

lemma View.valid (v : View i j S x y d) : d.Valid Net.H := by
  apply v.face.valid <;> rw [v.wall]
  · rw [v.left];exact (posts i j S).1
  rw [v.right];exact (posts i j S).2

lemma center_in (a : Adj x y) : x∈overlap x y ∧ y∈overlap x y := by
  let d := frame 1 1 ∅ (upright x y)
  have z : Faces x y d.pt := upright_ok a
  rw [← z.patch]
  exact ⟨Board.mem_patch.mpr ⟨12,by decide,z.home.1⟩,Board.mem_patch.mpr ⟨17,by decide,z.home.2⟩⟩

lemma View.off (v : View i j S x y d) (g : d.live Net.H) : ¬ Cross i j S := by
  apply mt _ g.1
  intro t
  rw [Board.final,v.wall,v.left,v.right]
  exact Link.of_path (to_wire t)

lemma View.on_full (v : View i j S x y d) (g : d.live Net.H) (h : overlap x y⊆rect i j) :
    Cross i j (S ∪ overlap x y) := by
  have a := Board.all_open v.valid g
  rw [v.face.patch,v.wall,v.left,v.right] at a
  exact (wired_iff h).mpr (a.to_path (mem_union_left _ (posts i j S).1)
    (mem_union_left _ (posts i j S).2))

lemma View.play (v : View i j S x y d) (h : T⊆rect i j) : d.signal T = crossing i j (S∪T) := by
  have eq : Link (d.ext ∪ T) d.l d.r ↔ Cross i j (S∪T) := by
    rw [v.wall,v.left,v.right,wired_iff h]
    exact ⟨fun a => a.to_path (mem_union_left _ (posts i j S).1)
      (mem_union_left _ (posts i j S).2),Link.of_path⟩
  unfold Board.signal crossing indicatorObs
  split_ifs with b c c <;> first | rfl | exact (c (eq.mp b)).elim | exact (b (eq.mpr c)).elim

def cost (i j : ℕ) (ρ : Site → ℝ) (x y : Site) (S : Finset Site) :=
  mean (overlap x y).toList ρ (fun T => diff x (crossing i j) (S∪T))

lemma diff_ext {a : Site} (f : Obs) (ha : a∉S) (T : Finset Site) :
    diff a f (S∪T) = f (S∪insert a T) - f (S∪T.erase a) := by
  have e : (S∪T).erase a=S∪T.erase a := by
    ext w
    simp only [mem_union,mem_erase];grind
  rw [diff,union_insert,e]

lemma View.expected (v : View i j S x y d) (h : overlap x y⊆rect i j)
    (g : Disjoint S (overlap x y)) {a b : Site} (eq : d.pt m=a) (u : overlap a b=overlap x y)
    (w : a∈overlap x y) : d.expect ρ m=cost i j ρ a b S := by
  rw [Board.expect,v.face.patch,cost,u,eq]
  apply mean_congr
  intro T ht
  rw [toList_toFinset] at ht
  rw [diff_ext _ (fun e => disjoint_left.mp g e w),diff,
    v.play ((insert_subset w ht).trans h),v.play (((erase_subset _ _).trans ht).trans h)]

lemma cost_size (hp : Regular ρ) (i j : ℕ) (x y : Site) (S : Finset Site) :
    0 ≤ cost i j ρ x y S ∧ cost i j ρ x y S ≤ 1 := by
  constructor
  · exact mean_nonneg _ ρ _ (by norm_num) hp.1 _ fun T =>
      sub_nonneg.mpr (crossing_mono _ _ ((erase_subset _ _).trans (subset_insert _ _)))
  exact (mean_mono _ ρ _ (by norm_num) hp.1 (G:=fun _ => 1)
    (fun _ => (sub_le_self _ (crossing_range _ _ _).1).trans (crossing_range _ _ _).2)).trans_eq
      (mean_const _ _ _)

def Quiet (i j : ℕ) (S U : Finset Site) := Cross i j (S∪U) → Cross i j S
lemma Quiet.part (z : Quiet i j S U) (ht : T⊆U) : crossing i j (S∪T)=crossing i j S := by
  have a : Cross i j (S∪T) ↔ Cross i j S :=
    ⟨fun e => z (cross_mono (union_subset_union (Subset.refl _) ht) e),cross_mono subset_union_left⟩
  unfold crossing indicatorObs
  split_ifs with b c c <;> first | rfl | exact (c (a.mp b)).elim | exact (b (a.mpr c)).elim

lemma Quiet.zero (z : Quiet i j S U) (h : Disjoint S U) (ht : T⊆U) (hx : x∈U) :
    diff x (crossing i j) (S∪T)=0 := by
  rw [diff_ext _ (fun e => disjoint_left.mp h e hx),z.part (insert_subset hx ht),
    z.part ((erase_subset _ _).trans ht),sub_self]

lemma Quiet.zero_cost (z : Quiet i j S (overlap x y)) (h : Disjoint S (overlap x y))
    (a : Adj x y) (ρ : Site → ℝ) : cost i j ρ x y S = 0 := by
  unfold cost
  refine Eq.trans (mean_congr _ _ (G:=fun _ => 0) ?_) (mean_const _ _ _)
  intro T ht
  rw [toList_toFinset] at ht
  exact z.zero h ht (center_in a).1

end
end V4.Front
