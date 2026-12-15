import SquareSite.V4.Lanes
import Mathlib.Tactic.IntervalCases
/-! Individual bits of the rectangular transpose. -/
namespace V4.Packed
open Finset
variable {a b n d k i j : ℕ}

theorem low_pack (_hd : 0 < d) (n : ℕ) :
    low ((d*2)*n) d = pack (d*2) n (fun _ => 2^d-1) := by
  have D : 1 ≤ 2^d := Nat.two_pow_pos d
  have pos : 0 < 2^d+1 := by omega
  have eq : (2^d-1)*(2^d+1) = 2^(d*2)-1 := by
    rw [pow_mul,sq]
    have h := Nat.sub_add_cancel D
    have k := congrArg (fun x : ℕ => x * (2^d+1)) h
    rw [add_mul,one_mul,mul_add (2^d),mul_one] at k
    omega
  simp only [low,Nat.shiftLeft_eq',Nat.shiftLeft_eq,one_mul]
  change mask (d*2*n) / (2^d+1) = _
  rw [mask_eq,pow_mul,← geom_sum_mul_of_one_le (Nat.two_pow_pos (d*2)),← eq,← mul_assoc,
    Nat.mul_div_cancel _ pos,pack,sum_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma word_at_bit (w i x j : ℕ) (hj : j<w) :
    x.testBit (w*i+j) = (word w i x).testBit j := by
  simp [word_bit,hj]

lemma word_at (w x j : ℕ) (hw : 0<w) :
    x.testBit j = (word w (j/w) x).testBit (j%w) := by
  rw [← word_at_bit _ _ _ _ (Nat.mod_lt j hw),Nat.div_add_mod]

theorem low_bit (hd : 0 < d) (hn : d*2 ∣ n) (hk : k<n) :
    (low n d).testBit k = decide (k%(d*2) < d) := by
  obtain ⟨m,rfl⟩ := hn
  have a : 0 < d*2 := by omega
  have b : k/(d*2)<m := (Nat.div_lt_iff_lt_mul a).mpr (by rw [mul_comm]; exact hk)
  have c : ∀ _i : ℕ, _i < m → 2^d-1 < 2^(d*2) := by
    intro _ _
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show d < d*2 by omega)
    exact lt_of_le_of_lt (Nat.sub_le _ _) this
  rw [word_at _ _ _ a,low_pack hd,word_pack (f:=fun _ => 2^d-1) c b,Nat.testBit_two_pow_sub_one]

def marked (a b k : ℕ) : Prop := k%(b*2) < b ∧ a ≤ k%(a*2)
instance (a b k : ℕ) : Decidable (marked a b k) := by unfold marked; infer_instance

lemma selector (ha : 0<a) (hb : 0<b) (dna : a*2 ∣ n) (dnb : b*2 ∣ n)
    (hk : k<n) :
    ((low n b) &&& (low n a <<< a)).testBit k = decide (marked a b k) := by
  rw [Nat.testBit_and,low_bit hb dnb hk,Nat.testBit_shiftLeft,low_bit ha dna (show k-a < n by omega)]
  have e : (k ≥ a ∧ (k-a)%(a*2) < a) ↔ a ≤ k%(a*2) := by
    have t : 0 < a*2 := by omega
    have d := Nat.mod_lt k t
    by_cases h : k < a
    · rw [Nat.mod_eq_of_lt (a:=k) (by omega : k<a*2)]
      omega
    have eq : (k-a)%(a*2) = (k%(a*2)+a)%(a*2) := by
      rw [Nat.mod_add_mod,← Nat.add_mod_right (k-a) (a*2)]
      congr 1
      omega
    rw [eq,Nat.add_mod_eq_sub]
    rw [Nat.mod_eq_of_lt (by omega : a < a*2),Nat.mod_mod]
    split <;> omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,marked]
  exact and_congr_right fun _ => e

lemma swap_bit (m n w i x k : ℕ) (hk : k < m*n*w) (ha : 0 < w*2^i)
    (hb : 0 < m*(w*2^i)) (dna : w*2^i*2 ∣ m*n*w) (dnb : m*(w*2^i)*2 ∣ m*n*w) :
    let a := w*2^i
    let b := m*a
    let s := b-a
    (swap m n w i x).testBit k =
      ((x.testBit k ^^ ((x.testBit k ^^ x.testBit (s+k)) && decide (marked a b k))) ^^
        (decide (k ≥ s) && ((x.testBit (k-s) ^^ x.testBit (s+(k-s))) && decide (marked a b (k-s))))) := by
  simp only [swap,Nat.shiftLeft_eq',Nat.shiftRight_eq',Nat.xor_eq,Nat.land_eq,
    Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight]
  have f := selector ha hb dna dnb hk
  have g := selector ha hb dna dnb (show k-(m*(w*2^i)-w*2^i) < m*n*w by omega)
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft] at f g
  rw [← f,← g]
  simp only [Nat.shiftLeft_eq]
  rfl

end V4.Packed
