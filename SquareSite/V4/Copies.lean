import SquareSite.V4.Tile
import SquareSite.V4.Catalogue
namespace V4.Front
open Packed Net Route
set_option maxHeartbeats 620000
variable {x w b i j r u t : ℕ} {P : Product}

lemma test_eq (x i : ℕ) : bit x i = x.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [bit,Nat.beq_eq,Nat.land_eq,Nat.shiftRight_eq',Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

lemma shr (x i r : ℕ) : (Nat.shiftRight x i).testBit r = x.testBit (i+r) := by
  rw [Nat.shiftRight_eq',Nat.testBit_shiftRight]

lemma shift (x b : ℕ) : Nat.shiftLeft x b = x*2^b := by rw [Nat.shiftLeft_eq',Nat.shiftLeft_eq]

lemma tile_lt (w x b : ℕ) : tile w x b < 2^(w*2^b) := by
  induction b with
  | zero =>
    simp only [tile,Nat.land_eq,mask_eq,Nat.and_two_pow_sub_one_eq_mod,pow_zero,mul_one]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ b ih =>
    rw [tile,shift,pow_succ,mul_two,mul_add]
    exact cat_lt ih ih

lemma tile_word (hi : i<2^b) (w x : ℕ) : word w i (tile w x b) = word w 0 x := by
  induction b generalizing i with
  | zero =>
    rw [show i=0 by simpa using hi,word_zero (w:=w) (x:=tile w x 0) (by simpa using tile_lt w x 0),tile]
    simp [word]
  | succ b ih =>
    rw [tile,shift]
    rw [pow_succ] at hi
    by_cases e : i<2^b
    · rw [word_cat_left (tile_lt _ _ _) e,ih e]
    rw [show i=2^b+(i-2^b) by omega,word_cat_right (tile_lt _ _ _),ih (by omega)]

lemma fill_lt (w x b : ℕ) : fill w b x < 2^(w*2^b) := by
  induction b generalizing x with
  | zero =>
    rw [fill,pow_zero,mul_one]
    have := Nat.two_pow_pos w
    rw [mask_eq];split <;> omega
  | succ b ih =>
    rw [fill,shift w,pow_succ,mul_two,mul_add]
    exact cat_lt (ih _) (ih _)

lemma fill_word (hi : i<2^b) (w x : ℕ) :
    word w i (fill w b x) = if x.testBit i then mask w else 0 := by
  induction b generalizing i x with
  | zero =>
    rw [show i=0 by simpa using hi,word_zero (w:=w) (x:=fill w 0 x) (by simpa using fill_lt w x 0),fill,test_eq]
  | succ b ih =>
    rw [fill,shift w,shift 1,one_mul]
    rw [pow_succ] at hi
    by_cases e : i<2^b
    · rw [word_cat_left (fill_lt _ _ _) e,ih e]
    conv_lhs => rw [show i=2^b+(i-2^b) by omega,word_cat_right (fill_lt _ _ _),ih (by omega),shr]
    rw [Nat.add_sub_of_le (by omega)]

lemma fill_read (hi : i<2^b) (hr : r<w) (x : ℕ) :
    (if Nat.beq x 0 then 0 else fill w b x).testBit (w*i+r) = x.testBit i := by
  by_cases e : x=0
  · subst x
    simp
  rw [ite_eq_right (fun h => e (Nat.beq_eq.mp h)),word_at_bit _ _ _ _ hr,fill_word hi]
  cases x.testBit i <;> simp only [Bool.false_eq_true,ite_false,ite_true,mask_bit,decide_eq_true hr,
    Nat.zero_testBit]

lemma Product.L_bit (hi : i<2^P.depth) (hr : r<P.db.n) (j x : ℕ) :
    (P.L j x).testBit (P.db.n*i+r) = (seen P.layout j x).testBit (P.start+i) := by
  rw [Product.L,fill_read hi hr,word_bit,shift,one_mul,decide_eq_true hi,Bool.true_and,
    mul_zero,zero_add,shr]

lemma Product.R_bit (hi : i<2^P.depth) (hr : r<P.db.n) (j : ℕ) :
    (P.R j).testBit (P.db.n*i+r) = (P.db.v j).testBit r := by
  rw [Product.R,word_at_bit _ _ _ _ hr,tile_word hi,word_bit,decide_eq_true hr,
    Bool.true_and,mul_zero,zero_add]

lemma Product.row_lt (hi : i<2^P.depth) (hr : r<P.db.n) : P.db.n*i+r < P.many.n := by
  change _ < Nat.shiftLeft _ _
  rw [shift]
  have y := Nat.mul_le_mul_left P.db.n hi
  rw [Nat.mul_succ] at y
  omega

lemma Product.E_bit (hi : i<2^P.depth) (hr : r<P.db.n) (j k : ℕ) :
    (P.many.E j k).testBit (P.db.n*i+r) = (P.db.E j k).testBit r := by
  by_cases h : j=k
  · subst k;rw [diag _ _ _ (Product.row_lt hi hr),diag _ _ _ hr]
  simp only [ListDB.E,Nat.beq_eq,h,ite_false]
  split <;> exact Product.R_bit hi hr _

end V4.Front
