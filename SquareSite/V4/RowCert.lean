import SquareSite.V4.Secured
import SquareSite.V4.Model

namespace V4.Packed
open Finset
noncomputable section
set_option maxHeartbeats 650000
variable {n i j r u c : ℕ} {a : Bool} {m : Mat} {k : Step} {z : ℝ}

lemma for_all {f : ℕ → Bool} (h : every f n = true) (hi : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i=n
    · subst i; exact h.1
    exact ih h.2 (by omega)

def wden (k : Step) (a : Bool) : ℝ := (k.u:ℝ)^(pd a)*scale56
def poly (d : ℕ) (z : ℝ) (w : ℕ → ℕ) :=
  ∑ i ∈ range (d+1), (w i:ℝ)*basis z d i

lemma poly_mono {f g : Vec} {d : ℕ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i < d+1, f i ≤ g i) : poly d z f ≤ poly d z g := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i (mem_range.mp hi)))
    (basis_nonneg hz d i)

lemma scaled {d : ℕ} {f : Vec} {x : ℝ} (h : Spec z d f x) (l : little f = true) (k : ℕ) :
    poly d z (fun i => coeff f i*k) = x*k := by
  rw [h.expansion l,poly,sum_mul]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_mul]; ring

def loBasis (k : Step) (z : ℝ) (a : Bool) (j : ℕ) := weight k z a (j/5) * bar z (j%5)
def wl (m : Mat) (j i : ℕ) := word 56 j (m.getD i 0)
def wh (m : Mat) (j i : ℕ) := word 56 j (Nat.shiftRight (m.getD i 0) 2800)

lemma wlo (hk : k.Valid) (h : checkW k a m = true) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hj : j < 50) :
    poly (wd a) z (fun i => wl m j i*multW k a i) ≤ loBasis k z a j*wden k a := by
  rw [checkW,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  have p := scaled (lo_spec hk z a hj) (for_all (f:=fun j => little (lowW k a j)) h.1.1.2 hj) scale56
  refine le_trans (poly_mono (g:=fun i => coeff (lowW k a j) i*scale56) hz ?_) ?_
  · intro i hi
    have g := for_all h.2 hi
    rw [Bool.and_eq_true] at g
    have e := for_all g.1 hj
    exact Nat.le_of_ble_eq_true e
  rw [p,loBasis,wden]
  exact le_of_eq (by ring)

lemma whi (hk : k.Valid) (h : checkW k a m = true) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hj : j < 10) :
    weight k z a j*wden k a ≤ poly (wd a) z (fun i => wh m j i*multW k a i) := by
  rw [checkW,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  have p := scaled (hi_spec hk z a hj) (for_all (f:=fun j => little (highW k a j)) h.1.2 hj) scale56
  refine le_trans ?_ (poly_mono (f:=fun i => coeff (highW k a j) i*scale56) hz ?_)
  · rw [p,wden]; exact le_of_eq (by ring)
  intro i hi
  have g := for_all h.2 hi
  rw [Bool.and_eq_true] at g
  have e := for_all g.2 hj
  exact Nat.le_of_ble_eq_true e

def mix (x : Vec) (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, (x j:ℝ) * a j

lemma mix_mono {a b : ℕ → ℝ} (h : ∀ j < n, a j ≤ b j) (x : Vec) :
    mix x a n ≤ mix x b n := by
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j (mem_range.mp hj)) (Nat.cast_nonneg _)

lemma mix_mul (x : Vec) (a : ℕ → ℝ) (n : ℕ) (d : ℝ) :
    mix x (fun j => a j*d) n = mix x a n * d := by simp [mix,sum_mul,mul_assoc]

lemma mix_matrix (x : Vec) (w : ℕ → Vec) (u : Vec) (n d : ℕ) (z : ℝ) :
    mix x (fun j => poly d z (fun i => w j i*u i)) n =
    poly d z (fun i => (∑ j ∈ range n, w j i * x j)*u i) := by
  simp only [mix,poly,mul_sum,Nat.cast_mul,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem weighted (hk : k.Valid) (h : checkW k a m = true) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {x y : Vec} (g : ∀ c ∈ m, dot 56 (Nat.shiftRight c 2800) 10 x ≤ dot 56 c 50 y) :
    mix x (weight k z a) 10 ≤ mix y (loBasis k z a) 50 := by
  have hp : 0 < wden k a := by
    have u0 : 0 < (k.u:ℝ) := by exact_mod_cast hk.1
    unfold wden scale56
    positivity
  apply le_of_mul_le_mul_right _ hp
  rw [← mix_mul,← mix_mul]
  refine (mix_mono (fun _ hj => whi hk h hz hj) x).trans
    (le_trans ?_ (mix_mono (fun _ hj => wlo hk h hz hj) y))
  rw [mix_matrix x (wh m),mix_matrix y (wl m)]
  apply poly_mono hz
  intro i hi
  have l : m.length = wd a + 1 := by
    rw [checkW,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
    exact h.1.1.1
  have hi' : i<m.length := l.symm ▸ hi
  apply Nat.mul_le_mul_right
  exact g _ (show m.getD i 0 ∈ m by simp [List.getD,hi'])

end
end V4.Packed
