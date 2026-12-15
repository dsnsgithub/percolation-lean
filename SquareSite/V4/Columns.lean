import SquareSite.V4.Flutter

namespace V4.Packed
variable {x w i j d r c z : ℕ}

theorem read_cut (i d w x : ℕ) (hj : j<w) :
    (read i d (cut w d x)).testBit j = x.testBit (w*(i%2^d)+j) := by
  induction d generalizing x with
  | zero => simp [cut,read,Nat.mod_one]
  | succ d ih =>
    rw [cut,read]
    simp only [Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.shiftRight_eq',Nat.land_eq]
    have e : (i >>> d) &&& 1 = i / 2^d % 2 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [e,Nat.mod_pow_succ]
    rcases (show i/2^d%2=0 ∨ i/2^d%2=1 by omega) with k|k
    · rw [k]
      change (read i d (cut w d (x &&& mask (w*2^d)))).testBit j = _
      rw [ih,mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow]
      have a := Nat.mul_le_mul_left w (Nat.mod_lt i (Nat.two_pow_pos d))
      rw [Nat.mul_succ] at a
      simp [show w*(i%2^d)+j < w*2^d by omega]
    · rw [k]
      change (read i d (cut w d (x >>> (w*2^d)))).testBit j = _
      rw [ih,Nat.testBit_shiftRight]
      congr 1
      ring

theorem col_bit (t : Tags) (g : ℕ) (hc : c<512) (hr : r < 256) (hz : z<112) :
    (read (c%256*2+c/256) 9 (columns t g)).testBit (112*r+z) =
      (t.atN g).testBit (57344*r+112*c+z) := by
  have h : c%256*2+c/256 < 2^9 := by norm_num; omega
  rw [columns,read_cut _ _ _ _ (by omega),Nat.mod_eq_of_lt h]
  have e : 28672*(c%256*2+c/256)+(112*r+z) = stage (2^8) r c z := by
    unfold stage
    norm_num
    omega
  rw [e,trans_bit _ _ _ _ (by decide) hr hc hz]
  congr 1
  omega

theorem grp_eq (t : Tags) (g : ℕ) (hg : g < 10) : group t g = columns t g := by
  interval_cases g <;> rfl

theorem half_bit (n x q : ℕ) (hr : r < n) (hz : z<112) :
    (half n x q).testBit (112*r+z) = (x.testBit (q+(112*r+z)) && decide (z<56)) := by
  have a : ∀ i < n, (2:ℕ)^56 - 1 < 2^112 := fun _ _ => by decide
  rw [half,Nat.land_eq,Nat.testBit_and,Nat.shiftRight_eq',Nat.testBit_shiftRight,
    repeat_ok (by decide),mask_eq]
  have b : Nat.mul (pack 112 n (fun _ => 1)) (2^56-1) =
      pack 112 n (fun _ => 2^56-1) := by
    change pack 112 n (fun _ => 1) * (2^56-1) = _
    rw [mul_comm,pack_mul]
    simp
  rw [b,word_at_bit _ _ _ _ hz,word_pack (f:=fun _ => 2^56-1) a hr,
      Nat.testBit_two_pow_sub_one]

theorem get_digit (t : Tags) (q s k : ℕ) (hg : k/5<10) (h : s*5+k%5<512)
    (hq : q=0 ∨ q=56) (hr : r < 256) :
    word 112 r (get (group t) 256 q s k) =
      word 56 (1024*r+2*(s*5+k%5)+q/56) (t.atN (k/5)) := by
  have eq : get (group t) 256 q s k =
      half 256 (read ((s*5+k%5)%256*2+(s*5+k%5)/256) 9 (columns t (k/5))) q := by
    rw [← grp_eq _ _ hg]
    rfl
  rw [eq]
  apply Nat.eq_of_testBit_eq
  intro u
  rw [word_bit,word_bit]
  by_cases hx : u<56
  · rw [half_bit _ _ _ hr (by omega)]
    simp only [hx,show u<112 by omega,decide_true,Bool.true_and,Bool.and_true]
    rw [show q+(112*r+u) = 112*r+(q+u) by omega,col_bit _ _ h hr (by omega)]
    congr 1
    omega
  · by_cases hv : u<112
    · rw [half_bit _ _ _ hr hv]
      simp [hx]
    · simp [hx,hv]

end V4.Packed
