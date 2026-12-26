import SquareSite.V4.DiagramDP
import SquareSite.V4.Numbers
namespace V4.Net
open Packed Route
variable {u v w : Vec} {i j a b n r c s k : ℕ}

lemma num_low (p : ℕ → Bool) (n : ℕ) :
    num p (n+1) = (p 0).toNat + 2*num (fun j => p (j+1)) n := by
  induction n with
  | zero => cases h : p 0 <;> simp [num,h]
  | succ n ih =>
    rw [num,ih,num,mul_add,pow_succ]
    split <;> omega

lemma correct_carry (x y c r : ℕ) :
    ((Nat.xor (Nat.xor x y) c).testBit r).toNat + 2*((carry x y c).testBit r).toNat =
    (x.testBit r).toNat+(y.testBit r).toNat+(c.testBit r).toNat := by
  simp only [carry,Nat.xor_eq,Nat.land_eq,Nat.lor_eq,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases x.testBit r <;> cases y.testBit r <;> cases c.testBit r <;> rfl

lemma plus_eq (e : plus u v w s k c = true) (r : ℕ) :
    cell w r s k = cell u r s k + cell v r s k + (c.testBit r).toNat := by
  induction k generalizing s c with
  | zero =>
    rw [plus,Nat.beq_eq] at e
    simp [cell,num,e]
  | succ k ih =>
    rw [plus,Bool.and_eq_true,Nat.beq_eq] at e
    have p (f : Vec) : cell f r s (k+1) = ((f s).testBit r).toNat + 2*cell f r (s+1) k := by
      rw [cell,num_low,cell,add_zero]
      simp [add_comm,add_left_comm]
    rw [p,p u,p v,ih e.2,← e.1]
    have h := correct_carry (u s) (v s) c r
    omega

lemma plus_at (h : plusAll u v w j n = true) (hi : i<n) (r : ℕ) :
    cell w r (12*i) 12 = cell u r (12*i) 12 + cell (priorCost v j i) r 0 12 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [plusAll,Bool.and_eq_true] at h
    by_cases e : i=n
    · subst n
      simpa [cell,col] using plus_eq h.1 r
    exact ih h.2 (by omega)

def tally (v : Vec) (r s a b : ℕ) := cell v r (12*(72*s+(9*a+b))) 12

lemma tally_add (h : plusAll u v w j 144 = true) (r : ℕ)
    (hs : s<2) (ha : a<8) (hb : b<9) :
    tally w r s a b = tally u r s a b +
      (if j%2 = s then if a=0 then 0 else tally v r s (a-1) b
       else if b=0 then 0 else tally v r s a (b-1)) := by
  let i := 72*s+(9*a+b)
  have hl : i/72=s := by unfold i; omega
  have hm : i%72=9*a+b := by unfold i; omega
  have ht : i%9=b := by unfold i; omega
  refine (plus_at h (i:=i) (by unfold i;omega) r).trans ?_
  congr 1
  by_cases e : j%2=s
  · rw [ite_eq_left e]
    by_cases l : a=0
    · apply Eq.trans (cell_zero (fun k _ => ?_))
      · rw [ite_eq_left l]
      simp [priorCost,hl,hm,e,l,Nat.ble_eq,Nat.not_le.mpr hb]
    rw [ite_eq_right l]
    have f : i-9=72*s+(9*(a-1)+b) := by unfold i;omega
    simp [cell,priorCost,col,hl,hm,e,Nat.ble_eq,show 9≤9*a+b by omega,f,tally]
  rw [ite_eq_right e]
  by_cases l : b=0
  · rw [ite_eq_left l]
    apply cell_zero
    intro k _
    simp [priorCost,hl,ht,e,l,Nat.ble_eq]
  rw [ite_eq_right l]
  have f : i-1=72*s+(9*a+(b-1)) := by unfold i;omega
  simp [cell,priorCost,col,hl,ht,e,Nat.ble_eq,show 1≤b by omega,f,tally]

end V4.Net
