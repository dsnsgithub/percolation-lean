import SquareSite.V4.BitTranspose
import SquareSite.V4.Concat

namespace V4.Packed
set_option exponentiation.threshold 600
variable {w r i j k u b x h : ℕ} {v : Vec}

lemma spread_lt (hw : w≤512) (i x : ℕ) : spread w i x < 2^(512*2^i) := by
  induction i generalizing x with
  | zero =>
    have e : spread w 0 x = word w 0 x := by simp [spread,word,Nat.mul_eq,Nat.shiftRight_eq']
    rw [e,pow_zero,mul_one]
    exact lt_of_lt_of_le (word_lt _ _ _) (Nat.pow_le_pow_right (by decide) hw)
  | succ i ih =>
    simp only [spread,Nat.shiftLeft_eq',Nat.shiftLeft_eq]
    rw [pow_succ,mul_two,mul_add]
    exact cat_lt (ih _) (ih _)

lemma spread_bit (hw : w≤512) (hr : r<2^i) (hj : j<w) (x : ℕ) :
    (spread w i x).testBit (512*r+j) = x.testBit (w*r+j) := by
  induction i generalizing r x with
  | zero =>
    have : r=0 := by simpa using hr
    subst r
    simp [spread,Nat.land_eq,mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,hj]
  | succ i ih =>
    rw [spread,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq,cat_eq,Nat.testBit_two_pow_mul_add _ (spread_lt hw i _)]
    rw [pow_succ,mul_two] at hr
    by_cases t : r<2^i
    · have e := Nat.mul_le_mul_left w t
      rw [Nat.mul_succ] at e
      rw [ite_eq_left (by omega),ih t,Nat.land_eq,mask_eq,Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and]
    · rw [ite_eq_right (by omega),show 512*r+j-512*2^i=512*(r-2^i)+j by omega,
        ih (by omega),Nat.shiftRight_eq',Nat.testBit_shiftRight]
      rw [← add_assoc,← mul_add,Nat.add_sub_of_le (by omega)]

lemma one_bit (hw : w≤512) (hr : r<256) (hj : j<w) (x : ℕ) :
    (onePlane (planes w x) j).testBit r = x.testBit (w*r+j) := by
  rw [onePlane,word_bit,decide_eq_true hr,Bool.true_and,planes]
  have t := Small.trans_bit 8 r j 0 (by decide) hr (by omega) (by decide) (spread w 8 x)
  rw [Small.stage,show (2:ℕ)^8=256 by decide] at t
  simp only [Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,zero_mul,zero_add,add_zero,mul_one] at t
  rw [show 256*(2*(j%256)+j/256)+r = j%256*512+(j/256*256+r) by omega,t,
    mul_comm r 512,spread_bit hw (by simpa using hr : r < 2^8) hj]

lemma bit_match (hw : w ≤ 512) (he : u+h ≤ w) (hr : r<256)
    (e : matchesBits (planes w x) v b u h = true) (hj : j<h) :
    x.testBit (w*r+(u+j)) = (v j).testBit (256*b+r) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [matchesBits,Bool.and_eq_true,Nat.beq_eq] at e
    by_cases t : j=h
    · subst j
      have p := congrArg (fun z : ℕ => z.testBit r) e.1
      simpa only [one_bit hw hr (show u+h<w by omega),word_bit,decide_eq_true hr,Bool.true_and] using p
    exact ih (by omega) e.2 (by omega)

end V4.Packed
