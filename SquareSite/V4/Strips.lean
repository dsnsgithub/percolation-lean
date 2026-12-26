import SquareSite.V4.Local

/-! The strip comparison for concentric rectangles, with a common ambient box.
Each increment removes 20 layers on the corresponding pair of sides. -/
open SquareSite Finset
namespace V4
noncomputable section

def edge (n r : ℕ) := 20*(n+r)
def width (n : ℕ) := 40*n+4
def volume (n : ℕ) := rect (width n) (width n)
def both (i : ℕ) := slab (-(i:ℤ)) 10 ∪ slab i 10
def bandX (n i : ℕ) := (both i ×ˢ slab 0 (width n)) ∩ volume n
def bandY (n j : ℕ) := (slab 0 (width n) ×ˢ both j) ∩ volume n

def H (n : ℕ) (p : Site → ℝ) (r s : ℕ) : ℝ :=
  mean (volume n).toList p (crossing (edge n r) (edge n s))

lemma both_card (i : ℕ) : (both i).card ≤ 42 := by
  refine (card_union_le _ _).trans ?_
  rw [card_slab,card_slab]

variable {n i j r s : ℕ} {p d : Site → ℝ}

lemma bandX_card (hn : 0 < n) (i : ℕ) : (bandX n i).card ≤ 4000*n := by
  refine (card_le_card inter_subset_left).trans ?_
  rw [card_product,card_slab]
  refine (Nat.mul_le_mul_right _ (both_card i)).trans ?_
  unfold width
  omega

lemma bandY_card (hn : 0 < n) (j : ℕ) : (bandY n j).card ≤ 4000*n := by
  refine (card_le_card inter_subset_left).trans ?_
  rw [card_product,card_slab,mul_comm]
  refine (Nat.mul_le_mul_right _ (both_card j)).trans ?_
  unfold width
  omega

lemma bandX_out (n r j : ℕ) {x : Site} (h : x ∈ bandX n (edge n (r+1))) :
    x ∉ rect (edge n r) j := by
  have a := (mem_product.mp (mem_inter.mp h).1).1
  simp only [both,mem_union,mem_slab,edge] at a
  simp only [mem_rect,edge]
  omega

lemma bandY_out (n i s : ℕ) {x : Site} (h : x ∈ bandY n (edge n (s+1))) :
    x ∉ rect i (edge n s) := by
  have a := (mem_product.mp (mem_inter.mp h).1).2
  simp only [both,mem_union,mem_slab,edge] at a
  simp only [mem_rect,edge]
  omega

lemma around_volume (hr : r < n) (hs : s < n) (x : Site)
    (h : x ∈ rect (edge n (r+1)) (edge n (s+1))) : around x 3 ⊆ volume n := by
  intro y hy
  simp only [volume,width,mem_rect,mem_around,edge] at h hy ⊢
  omega

lemma screen_in_bands (hl : ∀ x ∈ rect i j, around x 3 ⊆ volume n)
    (x : Site) (hx : x ∈ rect i j) (hi : ¬interior i j x) :
    screen x ⊆ bandX n i ∪ bandY n j := by
  intro y hy
  have h := (mem_filter.mp hy).1
  have v := hl x hx h
  have a := mem_product.mp v
  by_contra hh
  have h₁ : y.1 ∉ both i := fun e => hh (mem_union_left _
    (mem_inter.mpr ⟨mem_product.mpr ⟨e,a.2⟩,v⟩))
  have h₂ : y.2 ∉ both j := fun e => hh (mem_union_right _
    (mem_inter.mpr ⟨mem_product.mpr ⟨a.1,e⟩,v⟩))
  apply hi
  intro z hz
  simp only [both,mem_union,mem_slab,mem_rect,mem_around] at h₁ h₂ hx h hz ⊢
  omega

lemma crossing_range (i j : ℕ) (S : Finset Site) :
    0 ≤ crossing i j S ∧ crossing i j S ≤ 1 := by
  unfold crossing indicatorObs
  split <;> norm_num

lemma crossing_abs (i j k l : ℕ) (S : Finset Site) :
    |crossing i j S - crossing k l S| ≤ 1 :=
  abs_le.mpr (by
    obtain ⟨a,b⟩ := crossing_range i j S
    obtain ⟨c,d⟩ := crossing_range k l S
    constructor <;> linarith)

theorem H_range (hp : Regular p) (n r s : ℕ) : 0 ≤ H n p r s ∧ H n p r s ≤ 1 := by
  refine ⟨mean_nonneg _ _ _ (by norm_num) hp.1 _ (fun S => (crossing_range _ _ S).1),?_⟩
  rw [← mean_const (volume n).toList p 1]
  exact mean_mono _ _ _ (by norm_num) hp.1 fun S => (crossing_range _ _ S).2

theorem bandX_bound (hp : Regular p) (n r s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let i := edge n (r+1)
    let j := edge n (s+1)
    t^3 * charge (volume n) p (crossing i j) (bandX n i) ≤
      t^4 * (H n p r (s+1)-H n p (r+1) (s+1)) + 4*((bandX n i).card:ℝ)^2 := by
  let F := crossing (edge n (r+1)) (edge n (s+1))
  let G := crossing (edge n r) (edge n (s+1))
  have h := strip_bound hp.1 (show bandX n (edge n (r+1)) ⊆ volume n from inter_subset_right)
    F G (fun v hv S => crossing_outside (bandX_out _ _ _ hv) S) (crossing_abs _ _ _ _) ht
  have e : (fun S => |F S-G S|) = (fun S => G S-F S) := by
    funext S
    have w : F S ≤ G S := indicator_le (cross_horiz (by unfold edge; omega))
    rw [abs_of_nonpos (sub_nonpos.mpr w),neg_sub]
  rw [e,mean_sub] at h
  exact h

theorem bandY_bound (hp : Regular p) (n r s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let i := edge n (r+1)
    let j := edge n (s+1)
    t^3 * charge (volume n) p (crossing i j) (bandY n j) ≤
      t^4 * (H n p (r+1) (s+1)-H n p (r+1) s) + 4*((bandY n j).card:ℝ)^2 := by
  let F := crossing (edge n (r+1)) (edge n (s+1))
  let G := crossing (edge n (r+1)) (edge n s)
  have h := strip_bound hp.1 (show bandY n (edge n (s+1)) ⊆ volume n from inter_subset_right)
    F G (fun v hv S => crossing_outside (bandY_out _ _ _ hv) S) (crossing_abs _ _ _ _) ht
  have e : (fun S => |F S-G S|) = (fun S => F S-G S) := by
    funext S
    have w : G S ≤ F S := indicator_le (cross_vert (by unfold edge; omega))
    rw [abs_of_nonneg (sub_nonneg.mpr w)]
  rw [e,mean_sub] at h
  exact h

theorem strip_drift (hp : Regular p) (hd : ∀ v, -2 ≤ d v)
    (hr : r < n) (hs : s < n) {t : ℝ} (ht : 0 ≤ t)
    (ok : LocalTest (edge n (r+1)) (edge n (s+1)) p d) :
    -(t^3 * drift (volume n) p d (edge n (r+1)) (edge n (s+1))) ≤
      loss * (t^4 * (H n p r (s+1)-H n p (r+1) s) + 8*(4000*(n:ℝ))^2) := by
  let i := edge n (r+1)
  let j := edge n (s+1)
  let X := bandX n i
  let Y := bandY n j
  let C := charge (volume n) p (crossing i j)
  have hl := around_volume hr hs
  have hv : rect i j ⊆ volume n := fun x hx => hl x hx (around_center _ _)
  have h := drift_lower (by unfold i edge; omega) hp hd hv hl (screen_in_bands hl) ok
  have e : C (X ∪ Y) ≤ C X + C Y := by
    unfold C charge
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => bill_nonneg hp (crossing_mono i j) _ _)
  have hn : 0 < n := by omega
  have bX : (X.card:ℝ) ≤ 4000*n := by exact_mod_cast bandX_card hn i
  have bY : (Y.card:ℝ) ≤ 4000*n := by exact_mod_cast bandY_card hn j
  have b : t^3 * (C X + C Y) ≤ t^4 * (H n p r (s+1)-H n p (r+1) s) +
      8 * (4000*(n:ℝ))^2 := by
    have u := bandX_bound hp n r s ht
    have v := bandY_bound hp n r s ht
    dsimp only at u v
    unfold C X Y i j at *
    linarith only [u,v,pow_le_pow_left₀ (by positivity) bX 2,pow_le_pow_left₀ (by positivity) bY 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b loss_pos.le)
  have g := mul_le_mul_of_nonneg_left e loss_pos.le
  have w : -drift (volume n) p d i j ≤ loss * (C X+C Y) := (neg_le.mp h).trans g
  rw [mul_left_comm loss,← mul_neg]
  exact mul_le_mul_of_nonneg_left w (by positivity)

end
end V4
