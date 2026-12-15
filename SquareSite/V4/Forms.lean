import SquareSite.V4.Ledger

/-! Soundness of packed linear inequalities at a window. -/
open Finset
namespace V4.Packed
set_option exponentiation.threshold 60000
variable {b : Book} {n r i j k w t : ℕ} {c : ℕ} {f : Nat → Program}

def dot (w c l : ℕ) (a : Vec) : ℕ := ∑ j ∈ range l, word w j c * a j

lemma dots_pack (w v c l n : ℕ) (a : Vec) (g : ℕ → Vec)
    (h : ∀ j < l, a j = pack v n (fun i => g i j)) :
    dots w a c l = pack v n (fun i => dot w c l (g i)) := by
  induction l with
  | zero => simp [dot,dots,pack]
  | succ l ih =>
    change dots w a c l + word w l c * a l = _
    rw [ih (fun j hj => h j (by omega)),h l (by omega),pack_mul,pack_add]
    apply pack_congr
    intro i _
    simp only [dot,sum_range_succ]

lemma dot_bound (a : Vec) {l c w b : ℕ} (h : ∀ i<l, a i ≤ b) :
    dot w c l a ≤ l * (2^w*b) := by
  refine le_trans (sum_le_sum (g:=fun _ => 2^w*b) ?_) ?_
  · intro i hi
    exact Nat.mul_le_mul (word_lt _ _ _).le (h i (mem_range.mp hi))
  simp

lemma all_spec {u : ℕ → Bool} {xs : Mat} (h : all u xs = true)
    (hc : c ∈ xs) : u c = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [all,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | e
    · exact h.1
    exact ih h.2 e

lemma allM_spec {x : Vec} {y : ℕ → Vec} {l : ℕ}
    (h : allM f n x y l = true) (hk : k<l) : f k n x (y k) = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [allM,Bool.and_eq_true] at h
    by_cases e : k=l
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

lemma ten_spec {u : ℕ → Bool} (h : Ten.all u = true) (hi : i<10) : u i = true := by
  simp only [Ten.all,Bool.and_eq_true] at h
  interval_cases i <;> tauto

lemma sizes_le (hi : i<10) : sizes.atN i ≤ 24 := by interval_cases i <;> decide

lemma half_lt (n x q : ℕ) : half n x q < 2^(112*n) := by
  have H : repeat1 n 112 * mask 56 = pack 112 n (fun _ => 2^56-1) := by
    rw [repeat_ok (by decide),mask_eq,mul_comm,pack_mul]
    simp
  have e : half n x q ≤ repeat1 n 112 * mask 56 := Nat.and_le_right
  rw [H] at e
  exact lt_of_le_of_lt e (pack_lt fun _ _ => by decide)

def row (t : Tags) (r g : ℕ) := word (18*sizes.atN g) r (t.atN g)
def location (u k : ℕ) := 2*(u/2*5+k%5)+u%2
def colW (b : Book) (t : Tags) (r u k : ℕ) :=
  amount b (sizes.atN (k/5)) (row t r (k/5)) (location u k)
def biasW (b : Book) (t : Tags) (r g : ℕ) :=
  amount b (sizes.atN g) (row t r g) 580

lemma price_eq (t : Tags) (u i : ℕ) :
    price (group t) 256 u i = get (group t) 256 (u%2*56) (u/2) i := by
  have e : Nat.land u 1 = u%2 := Nat.and_two_pow_sub_one_eq_mod u 1
  unfold price
  rw [e,Nat.shiftRight_eq',Nat.shiftRight_eq_div_pow]
  rfl

lemma keys_eq {t : Tags} (x : Batch b) (h : test f t x = true) : x.keys = t := by
  rw [test,Bool.and_eq_true] at h
  have a (i : ℕ) (hi : i<10) : x.keys.atN i = t.atN i :=
    by
      have z := ten_spec h.1 hi
      rwa [Nat.beq_eq] at z
  have b0 := a 0 (by decide)
  have b1 := a 1 (by decide)
  have b2 := a 2 (by decide)
  have b3 := a 3 (by decide)
  have b4 := a 4 (by decide)
  have b5 := a 5 (by decide)
  have b6 := a 6 (by decide)
  have b7 := a 7 (by decide)
  have b8 := a 8 (by decide)
  have b9 := a 9 (by decide)
  cases t
  simp only [Ten.atN] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  exact (by rw [← b0,← b1,← b2,← b3,← b4,← b5,← b6,← b7,← b8,← b9])

lemma price_pack (hb : Capped b) (x : Batch b) (ht : t<116) (hi : i<50) :
    price (group x.vals) 256 t i = pack 112 256 (fun r => colW b x.keys r t i) := by
  rw [price_eq]
  unfold get
  rw [packed (half_lt 256 _ (t%2*56))]
  apply pack_congr
  intro r hr
  have H : i/5 < 10 := by omega
  have Y := (x.good hb (i/5) H).lines r hr
  have E : t%2*56=0 ∨ t%2*56=56 := by omega
  have l := get256 x.vals _ (t/2) i H (by omega) E hr
  rw [Nat.mul_div_cancel _ (by decide : 0<56)] at l
  exact l.trans (Y.read hb (sizes_le H) (by omega))

lemma bias_pack (hb : Capped b) (x : Batch b) (hi : i<10) :
    get (group x.vals) 256 0 58 (Nat.mul i 5) =
      pack 112 256 (fun r => biasW b x.keys r i) := by
  unfold get
  rw [packed (half_lt 256 _ 0)]
  apply pack_congr
  intro r hr
  have e : i*5/5=i := Nat.mul_div_cancel _ (by decide)
  have H : i*5/5 < 10 := by omega
  have l := get256 x.vals 0 58 (i*5) H (by omega) (by decide) hr
  have k : 2*(58*5+i*5%5)+0/56=580 := by omega
  conv_rhs at l => rw [k,e]
  exact l.trans (((x.good hb i hi).lines r hr).read hb (sizes_le hi) (by decide))

end V4.Packed
