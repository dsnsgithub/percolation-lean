import SquareSite.V4.Model

namespace V4.Net
open Packed Finset
noncomputable section
set_option maxHeartbeats 600000
variable {m n a b h : ℕ}

def average (p : ℝ) (n h : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range h, f i * coin p n i
def total (p q : ℝ) (m n : ℕ) (f : ℕ → ℕ → ℕ) :=
  average p m 8 (fun a => average q n 9 (fun b => f a b))
def Limited (f : ℕ → ℕ → ℕ) (m n : ℕ) :=
  ∀ a<8, ∀ b<9, m<a ∨ n<b → f a b=0

lemma avg_congr (p : ℝ) (n h : ℕ) {f g} (e : ∀ i<h, f i=g i) :
    average p n h f = average p n h g :=
  sum_congr rfl fun _ hi => congrArg (· * _) (e _ (mem_range.mp hi))

lemma avg_zero (p : ℝ) (n h : ℕ) {f} (e : ∀ i<h, f i=0) :
    average p n h f = 0 := sum_eq_zero fun _ hi => by rw [e _ (mem_range.mp hi),zero_mul]

lemma succ_avg {f c o : ℕ → ℝ} (_hn : n<h) (p : ℝ)
    (hc : ∀ i<h+1, n < i → c i=0) (hz : o h=0)
    (e : ∀ i<h+1, f i = c i + if i=0 then 0 else o (i-1)) :
    average p (n+1) (h+1) f = (1-p)*average p n (h+1) c + p*average p n (h+1) o := by
  unfold average
  have a (i : ℕ) (hi : i<h+1) :
      c i*coin p (n+1) i=(1-p)*(c i*coin p n i) := by
    by_cases b : n < i
    · rw [hc i hi b];ring
    rw [coin,coin,show n+1-i=n-i+1 by omega,pow_succ];ring
  have u (i : ℕ) : (if i=0 then (0:ℝ) else o (i-1))*coin p (n+1) i =
      if i=0 then 0 else p*(o (i-1)*coin p n (i-1)) := by
    cases i with
    | zero => simp
    | succ i => simp [coin,pow_succ];ring
  calc
    _ = ∑ i ∈ range (h+1), ((1-p)*(c i*coin p n i) +
        if i=0 then 0 else p*(o (i-1)*coin p n (i-1))) := by
      refine sum_congr rfl fun i hi => ?_
      have x := mem_range.mp hi
      rw [e i x,add_mul,a i x,u]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum]
      congr 1
      rw [sum_range_succ',sum_range_succ]
      simp [hz,mul_sum]

lemma avg_affine (q p : ℝ) (n h : ℕ) (c o : ℕ → ℝ) :
    average q n h (fun i => (1-p)*c i+p*o i) =
      (1-p)*average q n h c+p*average q n h o := by
  simp [average,add_mul,mul_assoc,sum_add_distrib,mul_sum]

variable {f c o : ℕ → ℕ → ℕ}
lemma incrementA (p q : ℝ) (hm : m<7) (hc : Limited c m n) (ho : Limited o m n)
    (e : ∀ a<8, ∀ b<9, f a b=c a b+(if a=0 then 0 else o (a-1) b)) :
    Limited f (m+1) n ∧ total p q (m+1) n f=(1-p)*total p q m n c+p*total p q m n o := by
  constructor
  · intro a ha b hb h
    rw [e a ha b hb,hc a ha b hb (by omega)]
    split
    · rfl
    rw [ho (a-1) (by omega) b hb (by omega)]
  apply succ_avg (h:=7) hm
  · intro a ha u
    exact avg_zero _ _ _ fun b hb => by simp [hc a ha b hb (.inl u)]
  · exact avg_zero _ _ _ fun b hb => by simp [ho 7 (by decide) b hb (.inl hm)]
  intro a ha
  unfold average
  by_cases z : a=0
  · rw [ite_eq_left z,add_zero]
    exact sum_congr rfl fun b hb => by dsimp only; rw [e a ha b (mem_range.mp hb)];simp [z]
  rw [ite_eq_right z,← sum_add_distrib]
  exact sum_congr rfl fun b hb => by simp [e a ha b (mem_range.mp hb),z,add_mul]

lemma incrementB (p q : ℝ) (hn : n<8) (hc : Limited c m n) (ho : Limited o m n)
    (e : ∀ a<8, ∀ b<9, f a b=c a b+(if b=0 then 0 else o a (b-1))) :
    Limited f m (n+1) ∧ total p q m (n+1) f=(1-q)*total p q m n c+q*total p q m n o := by
  constructor
  · intro a ha b hb h
    rw [e a ha b hb,hc a ha b hb (by omega)]
    split
    · rfl
    rw [ho a ha (b-1) (by omega) (by omega)]
  rw [total,total,total,← avg_affine]
  refine avg_congr _ _ _ fun a ha => ?_
  apply succ_avg (h:=8) hn
  · intro b hb y; simp [hc a ha b hb (.inr y)]
  · simp [ho a ha 8 (by decide) (.inr hn)]
  intro b hb
  rw [e a ha b hb,Nat.cast_add]
  split <;> simp

end
end V4.Net
