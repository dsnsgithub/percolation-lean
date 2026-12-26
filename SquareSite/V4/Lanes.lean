import SquareSite.V4.Packed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Linear operations on a finite vector encoded by one natural number.
First prove exact equalities over naturals. Digit comparisons are used
only after bounding the two sides separately. -/
open Finset
namespace V4.Packed
variable {n w i j x y : ℕ} {f g : Vec}

def pack (w n : ℕ) (f : Vec) : ℕ := ∑ i ∈ range n, f i * (2^w)^i
lemma mask_eq (w : ℕ) : mask w = 2^w-1 := by
  simp [mask,Nat.shiftLeft_eq]

lemma word_eq (w i x : ℕ) : word w i x = x / (2^w)^i % 2^w := by
  simp [word,mask_eq,Nat.shiftRight_eq_div_pow,pow_mul]

lemma word_eq' (w i x : ℕ) : word w i x = x / 2^(w*i) % 2^w := by
  rw [word_eq,pow_mul]

lemma word_lt (w i x : ℕ) : word w i x < 2^w := by
  rw [word_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma word_bit (w i x j : ℕ) :
    (word w i x).testBit j = (decide (j<w) && x.testBit (w*i+j)) := by
  rw [word_eq',← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma pack_add (w n : ℕ) (f g : Vec) :
    pack w n f + pack w n g = pack w n (fun j => f j + g j) := by
  simp [pack,add_mul,sum_add_distrib]

lemma pack_mul (w n c : ℕ) (f : Vec) :
    c * pack w n f = pack w n (fun j => c*f j) := by
  simp [pack,mul_sum,mul_assoc]

@[simp] lemma pack_zero (w n : ℕ) : pack w n (fun _ => 0) = 0 := by simp [pack]

lemma pack_congr (h : ∀ i < n, f i = g i) : pack w n f = pack w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma word_pack (h : ∀ j < n, f j < 2^w) (hi : i<n) : word w i (pack w n f) = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have a := h 0 (by omega)
    have b : pack w (n+1) f = f 0 + 2^w * pack w n (fun j => f (j+1)) := by
      rw [pack,sum_range_succ',pack,mul_sum,add_comm]
      simp only [pow_zero,mul_one]
      congr 1
      exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [b,word_eq]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt a,zero_add,← word_eq]
      exact ih (fun j hj => h _ (by omega)) (by omega)

lemma pack_word (w n x : ℕ) : pack w n (fun i => word w i x) = x % (2^w)^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,ih,Nat.mod_pow_succ,word_eq,mul_comm ((2^w)^n)]

lemma packed (h : x < 2^(w*n)) : x = pack w n (fun i => word w i x) := by
  rw [pack_word,← pow_mul,Nat.mod_eq_of_lt h]

lemma pack_lt (h : ∀ i < n, f i < 2^w) : pack w n f < 2^(w*n) := by
  rw [pow_mul]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := Nat.mul_le_mul_right ((2^w)^n) (h n (by omega))
    rw [Nat.succ_mul] at h₂
    rw [pack,sum_range_succ,← pack,pow_succ']
    omega

lemma repeat_ok (hw : 0<w) (n : ℕ) : repeat1 n w = pack w n (fun _ => 1) := by
  have t : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  change mask (n*w) / mask w = _
  rw [mask_eq,mask_eq,mul_comm n,pow_mul,pack,← geom_sum_mul_of_one_le t.le,
    Nat.mul_div_cancel _ (by omega)]
  simp

lemma top_ok (hw : 0<w) (n : ℕ) : top n w = pack w n (fun _ => 2^(w-1)) := by
  rw [top,Nat.shiftLeft_eq',Nat.shiftLeft_eq,repeat_ok hw,mul_comm,pack_mul]
  simp

lemma word_land (w i x y : ℕ) :
    word w i (x &&& y) = word w i x &&& word w i y := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [word_bit,Nat.testBit_and]
  cases decide (j < w) <;> simp

lemma le_sound (hw : 0<w) (hf : ∀ j < n, f j < 2^(w-1)) (hg : ∀ j < n, g j < 2^(w-1))
    (h : le n w (pack w n f) (pack w n g) = true) (hi : i<n) : f i ≤ g i := by
  let d := 2^(w-1)
  have a : 2^w = d+d := by
    unfold d
    conv_lhs => rw [← Nat.sub_add_cancel hw,pow_succ]
    exact mul_two _
  have b : 0 < d := Nat.two_pow_pos _
  let v := fun j => d + g j - f j
  have e : pack w n (fun _ => d) + pack w n g - pack w n f = pack w n v := by
    apply Nat.sub_eq_of_eq_add
    rw [pack_add,pack_add]
    apply pack_congr
    intro j hj
    have : f j < d := hf j hj
    unfold v
    omega
  unfold le at h
  rw [Nat.beq_eq,top_ok hw,Nat.land_eq] at h
  change (pack w n (fun _ => d) + pack w n g - pack w n f) &&& pack w n (fun _ => d)
    = pack w n (fun _ => d) at h
  rw [e] at h
  have c := congrArg (word w i) h
  have H : ∀ j < n, v j < 2^w := by
    intro j hj
    have : g j < d := hg j hj
    unfold v
    omega
  have T : ∀ _j : ℕ, _j < n → d < 2^w := fun _ _ => by omega
  rw [word_land,word_pack H hi,word_pack (f:=fun _ => d) T hi] at c
  have j := congrArg (fun z : ℕ => z.testBit (w-1)) c
  simp [Nat.testBit_and,d] at j
  by_contra bad
  have ctl : v i < d := by unfold v; omega
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow ctl).symm.trans j)

end V4.Packed
