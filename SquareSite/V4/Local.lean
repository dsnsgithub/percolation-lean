import SquareSite.V4.Charges

/-! From conditional 21-site scores to a differential inequality in a rectangle.
The ambient volume V can extend beyond the four sides. -/
open SquareSite Finset
namespace V4
noncomputable section

def window (x : Site) : Finset Site :=
  (around x 2).filter fun y => |y.1-x.1| + |y.2-x.2| ≤ (3:ℤ)

def interior (i j : ℕ) (x : Site) := around x 6 ⊆ rect i j

def LocalTest (i j : ℕ) (p d : Site → ℝ) : Prop :=
  ∃ f : Field, Balanced (crossing i j) f ∧
    ∀ x, interior i j x → ∀ S, Disjoint S (window x) →
      0 ≤ mean (window x).toList p (fun T => score (rect i j) (crossing i j) d f x (S ∪ T))

def drift (V : Finset Site) (p d : Site → ℝ) (i j : ℕ) :=
  ∑ v ∈ V, d v * mean V.toList p (diff v (crossing i j))

def charge (V : Finset Site) (p : Site → ℝ) (F : Obs) (B : Finset Site) :=
  ∑ v ∈ B, bill V p F v

variable {i j : ℕ} {V B : Finset Site} {p d : Site → ℝ} {f : Field}

lemma no_pivot {x : Site} (hx : x ∉ rect i j) (S : Finset Site) :
    diff x (crossing i j) S = 0 := by
  have a := crossing_outside hx (S.erase x)
  have b := crossing_outside hx S
  by_cases h : x ∈ S
  · rw [insert_erase h] at a
    exact sub_eq_zero.mpr (b.trans a)
  · rw [diff,erase_eq_of_notMem h,b,sub_self]

theorem drift_eq_score (hv : rect i j ⊆ V) (hf : Balanced (crossing i j) f) :
    drift V p d i j = ∑ x ∈ rect i j,
      mean V.toList p (score (rect i j) (crossing i j) d f x) := by
  have e : drift V p d i j =
      ∑ x ∈ rect i j, d x * mean V.toList p (diff x (crossing i j)) := by
    refine (sum_subset hv ?_).symm
    intro x _ hx
    have z : diff x (crossing i j) = fun _ => 0 := funext (no_pivot hx)
    rw [z,mean_const,mul_zero]
  rw [e,← mean_sum,← Finset.sum_congr (s₁:=rect i j) rfl
    (fun x _ => mean_scale V.toList p (diff x (crossing i j)) (d x)),← mean_sum]
  exact mean_congr _ _ fun S _ => (cancel hf (rect i j) d S).symm

lemma local_expectation (hp : Regular p) (hv : rect i j ⊆ V)
    {x : Site} (h : interior i j x)
    (good : ∀ S, Disjoint S (window x) →
      0 ≤ mean (window x).toList p (fun T => score (rect i j) (crossing i j) d f x (S ∪ T))) :
    0 ≤ mean V.toList p (score (rect i j) (crossing i j) d f x) := by
  have hw : window x ⊆ V := (filter_subset _ _).trans ((around_mono x
    (by decide : 2 ≤ 6)).trans (h.trans hv))
  apply conditional_nonneg V _ hw p hp.1
  intro S hs
  exact good S (disjoint_left.mpr (fun _ hw' => (mem_sdiff.mp (hs hw')).2))

def loss : ℝ := toll * 49
lemma loss_pos : 0 < loss := mul_pos toll_pos (by norm_num)

theorem drift_lower (hi : 0 < i) (hp : Regular p) (hd : ∀ v, -2 ≤ d v)
    (hv : rect i j ⊆ V) (hlarge : ∀ x ∈ rect i j, around x 3 ⊆ V)
    (hband : ∀ x ∈ rect i j, ¬interior i j x → screen x ⊆ B)
    (test : LocalTest i j p d) :
    -(loss * charge V p (crossing i j) B) ≤ drift V p d i j := by
  obtain ⟨f,hf,good⟩ := test
  let g := bill V p (crossing i j)
  have hg := bill_nonneg hp (crossing_mono i j) V
  rw [drift_eq_score hv hf]
  have h : ∀ x ∈ rect i j,
      -(toll * ∑ v ∈ B ∩ around x 3, g v) ≤
      mean V.toList p (score (rect i j) (crossing i j) d f x) := by
    intro x hx
    by_cases h : interior i j x
    · exact (neg_nonpos.mpr (mul_nonneg toll_pos.le (sum_nonneg fun _ _ => hg _))).trans
        (local_expectation hp hv h (good x h))
    have hs : screen x ⊆ B ∩ around x 3 := subset_inter (hband x hx h) (filter_subset _ _)
    have hl : around x 2 ∪ screen x ⊆ V := (union_subset
      (around_mono x (by decide : 2 ≤ 3)) (filter_subset _ _)).trans (hlarge x hx)
    have a := pay hp (crossing_mono i j) x (crossing_screen hi j x) hl
    have b := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => hg v)) toll_pos.le
    have c := mean_mono V.toList p _ (by norm_num) hp.1 (local_loss hf (crossing_mono i j) hd
      (rect i j) x)
    rw [mean_scale] at c
    change -(toll * ∑ v ∈ B ∩ around x 3, bill V p (crossing i j) v) ≤ _
    linarith only [a,b,c]
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_neg_distrib,← mul_sum,loss,mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (overlap_charge _ _ _ hg) toll_pos.le)

end
end V4
