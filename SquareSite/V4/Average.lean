import SquareSite.V4.Strips

/-! Telescoping the two moving pairs of sides. No asymptotic constants are
suppressed in the formal estimate. The scale is n = M^4 and the cut is M^3. -/
open SquareSite Finset
namespace V4
noncomputable section

def total (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ := ∑ r ∈ range n, ∑ s ∈ range n, f r s
def av (n : ℕ) (p : Site → ℝ) :=
  total n (fun r s => H n p (r+1) (s+1)) / (n:ℝ)^2
def sumDrift (n : ℕ) (p d : Site → ℝ) :=
  total n (fun r s => drift (volume n) p d (edge n (r+1)) (edge n (s+1)))

theorem total_le {n : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ r < n, ∀ s < n, f r s ≤ g r s) : total n f ≤ total n g :=
  sum_le_sum fun r hr => sum_le_sum fun s hs => h r (mem_range.mp hr) s (mem_range.mp hs)

theorem total_const (n : ℕ) (x : ℝ) : total n (fun _ _ => x) = (n:ℝ)^2*x := by
  simp [total,pow_two,mul_assoc]

theorem av_le {n : ℕ} {p : Site → ℝ} {x : ℝ} (hn : 0 < n)
    (h : ∀ r < n, ∀ s < n, H n p (r+1) (s+1) ≤ x) : av n p ≤ x := by
  rw [av,div_le_iff₀ (by positivity),mul_comm x,← total_const]
  exact total_le h

theorem le_av {n : ℕ} {p : Site → ℝ} {x : ℝ} (hn : 0 < n)
    (h : ∀ r < n, ∀ s < n, x ≤ H n p (r+1) (s+1)) : x ≤ av n p := by
  rw [av,le_div_iff₀ (by positivity),mul_comm x,← total_const]
  exact total_le h

lemma telescoping (n : ℕ) (f : ℕ → ℕ → ℝ) (h : ∀ r s, 0 ≤ f r s ∧ f r s ≤ 1) :
    total n (fun r s => f r (s+1) - f (r+1) s) ≤ 2*(n:ℝ) := by
  have a : total n (fun r s => f r (s+1) - f (r+1) (s+1)) ≤ (n:ℝ) := by
    unfold total
    rw [sum_comm]
    refine le_trans (b:= ∑ _s ∈ range n, (1:ℝ)) (sum_le_sum fun s _ => ?_) (by simp)
    rw [sum_range_sub' (fun r => f r (s+1))]
    exact (sub_le_self _ (h n _).1).trans (h 0 _).2
  have b : total n (fun r s => f (r+1) (s+1) - f (r+1) s) ≤ (n:ℝ) := by
    refine le_trans (b:= ∑ _r ∈ range n, (1:ℝ)) (sum_le_sum fun r _ => ?_) (by simp)
    rw [sum_range_sub (f (r+1))]
    exact (sub_le_self _ (h _ 0).1).trans (h _ n).2
  simp only [total,sum_sub_distrib] at a b ⊢
  linarith only [a,b]

def allowance : ℝ := loss * (2+8*4000^2)
theorem allowance_pos : 0 < allowance := mul_pos loss_pos (by norm_num)

lemma total_drift {p d : Site → ℝ} (hp : Regular p) (hd : ∀ v, -2 ≤ d v)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (good : ∀ r < n, ∀ s < n, LocalTest (edge n (r+1)) (edge n (s+1)) p d) :
    -(t^3 * sumDrift n p d) ≤
      loss * (t^4 * (2*(n:ℝ)) + (n:ℝ)^2 * (8*(4000*(n:ℝ))^2)) := by
  have h := total_le (n:=n)
    (f:=fun r s => -(t^3 * drift (volume n) p d (edge n (r+1)) (edge n (s+1))))
    (g:=fun r s => loss * (t^4 * (H n p r (s+1)-H n p (r+1) s) + 8*(4000*(n:ℝ))^2))
    (fun r hr s hs => strip_drift hp hd hr hs ht (good r hr s hs))
  have htel := telescoping n _ (H_range hp n)
  have e := total_const n ((4000*(n:ℝ))^2)
  unfold total at e
  simp only [total,sum_neg_distrib,← mul_sum,sum_add_distrib,e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ loss_pos.le)
  apply add_le_add (mul_le_mul_of_nonneg_left htel (by positivity))
  exact le_of_eq (by ring)

theorem av_drift {p d : Site → ℝ} (hp : Regular p) (hd : ∀ v, -2 ≤ d v)
    {M : ℕ} (hM : 0 < M)
    (good : ∀ r < M^4, ∀ s < M^4,
      LocalTest (edge (M^4) (r+1)) (edge (M^4) (s+1)) p d) :
    -(allowance/(M:ℝ)) ≤ sumDrift (M^4) p d / ((M^4:ℕ):ℝ)^2 := by
  have h := total_drift hp hd _ (t:=(M:ℝ)^3) (by positivity) good
  push_cast at h ⊢
  have h' : -((M:ℝ)^9 * sumDrift (M^4) p d) ≤ allowance*(M:ℝ)^16 := by
    unfold allowance
    linarith only [h]
  rw [le_div_iff₀ (by positivity),neg_mul,div_mul_eq_mul_div,← neg_div,
      div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (M:ℝ)^8 by positivity)
  linarith only [h']

end
end V4
