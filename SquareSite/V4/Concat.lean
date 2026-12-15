import SquareSite.V4.Columns

/-! Semantics of concatenated fields. -/
namespace V4.Packed
variable {w n m a b i x y j : ℕ}

lemma cat_eq (x y n : ℕ) : cat x y n = 2^n*y+x := by
  change x + (y <<< n) = _
  rw [Nat.shiftLeft_eq,add_comm,mul_comm y]

lemma cat_lt (hx : x < 2^a) (hy : y < 2^b) :
    cat x y a < 2^(a+b) := by
  rw [cat_eq,pow_add]
  have q := Nat.mul_le_mul_left (2^a) hy
  rw [Nat.mul_succ] at q
  omega

lemma word_cat_left (hx : x < 2^(w*n)) (hi : i<n) (y : ℕ) :
    word w i (cat x y (w*n)) = word w i x := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [word_bit,word_bit,cat_eq,Nat.testBit_two_pow_mul_add _ hx]
  by_cases h : j<w
  · have t := Nat.mul_le_mul_left w hi
    rw [Nat.mul_succ] at t
    rw [ite_eq_left (by omega)]
  · simp [h]

lemma word_cat_right (hx : x < 2^(w*n)) (i y : ℕ) :
    word w (n+i) (cat x y (w*n)) = word w i y := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [word_bit,word_bit,cat_eq,Nat.testBit_two_pow_mul_add _ hx,mul_add,
    ite_eq_right (by omega)]
  rw [show w*n+w*i+j-w*n = w*i+j by omega]

lemma word_zero (h : x < 2^w) : word w 0 x = x := by
  rw [word_eq,pow_zero,Nat.div_one,Nat.mod_eq_of_lt h]

lemma subword (x w n i j : ℕ) (hj : j<n) :
    word w j (word (w*n) i x) = word w (n*i+j) x := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [word_bit,word_bit,word_bit]
  by_cases h : k<w
  · have a := Nat.mul_le_mul_left w hj
    rw [Nat.mul_succ] at a
    rw [show w*(n*i+j)+k = w*n*i+(w*j+k) by ring]
    simp only [show w*j+k < w*n by omega,h,decide_true,Bool.true_and]
  · simp [h]

lemma word_slice (x w n i j : ℕ) (hj : j<n) :
    word w j (word (w*n) i x) = word w (i*n+j) x := by
  rw [mul_comm i,subword _ _ _ _ _ hj]

lemma get256 (t : Tags) (q s k : ℕ) (hg : k/5<10) (h : s*5+k%5<512)
    (hq : q=0 ∨ q=56) (hi : i < 256) :
    word 112 i (get (group t) 256 q s k) =
      word 56 (2*(s*5+k%5)+q/56) (word 57344 i (t.atN (k/5))) := by
  rw [get_digit t q s k hg h hq hi,add_assoc (1024*i)]
  exact (subword (t.atN (k/5)) 56 1024 i (2*(s*5+k%5)+q/56) (by omega)).symm

lemma cat_strict (hx : x < 2^(w*n)) (hy : y < 2^(w*m)) :
    cat x y (w*n) < 2^(w*(n+m)) := by
  rw [mul_add]
  exact cat_lt hx hy

end V4.Packed
