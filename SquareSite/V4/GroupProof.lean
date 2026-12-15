import SquareSite.V4.GroupRead
import SquareSite.V4.Readout
namespace V4.Packed
open Net
set_option maxHeartbeats 550000
set_option exponentiation.threshold 1024
variable {f : ℕ → Tags} {a : Address} {y : ℕ → Table} {v : Vec}
  {n i j g b k h lo : ℕ}

lemma gluePlane_lt (f : ℕ → Tags) (g j lo n : ℕ) :
    gluePlane f g j lo n < 2^(256*2^n) := by
  induction n generalizing lo with
  | zero => rw [gluePlane,pow_zero,mul_one];exact word_lt _ _ _
  | succ n ih =>
    rw [gluePlane,pow_succ,mul_two,mul_add]
    exact cat_lt (ih _) (ih _)

lemma glue_plane (hi : i<2^n) (f : ℕ → Tags) (g j lo : ℕ) :
    word 256 i (gluePlane f g j lo n) =
      onePlane (planes (18*sizes.atN g) ((f (lo+i)).atN g)) j := by
  induction n generalizing lo i with
  | zero =>
    rw [show i=0 by simpa using hi,add_zero,gluePlane]
    exact word_zero (word_lt 256 _ _)
  | succ n ih =>
    rw [gluePlane]
    rw [pow_succ] at hi
    by_cases e : i<2^n
    · rw [word_cat_left (gluePlane_lt _ _ _ _ _) e,ih e]
    conv_lhs => rw [show i=2^n+(i-2^n) by omega,word_cat_right (gluePlane_lt _ _ _ _ _),ih (by omega)]
    rw [add_assoc,Nat.add_sub_of_le (by omega)]

lemma grouped_bits (hi : i<2^n) (e : groupedBits f g lo b n v h=true) :
    matchesBits (planes (18*sizes.atN g) ((f i).atN g)) v (2^n*b+i) lo h=true := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [groupedBits,Bool.and_eq_true,Nat.beq_eq] at e
    rw [matchesBits,Bool.and_eq_true,Nat.beq_eq]
    have q := congrArg (word 256 i) e.1
    rw [glue_plane hi,zero_add,subword _ _ _ _ _ hi] at q
    exact ⟨q,ih e.2⟩

lemma grouped_row {w : ℕ → Vec} (hi : i<2^n) (e : groupedRow f g b n w h=true) :
    groupMatch (planes (18*sizes.atN g) ((f i).atN g)) w (2^n*b+i) h=true := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [groupedRow,Bool.and_eq_true] at e
    rw [groupMatch,Bool.and_eq_true]
    exact ⟨grouped_bits hi e.1,ih e.2⟩

theorem read_grouped (hi : i<2^n) (e : inspectGroups f b n y a h = true) :
    auditTag (f i) (2^n*b+i) y a h = true := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [inspectGroups,Bool.and_eq_true,oneGroup] at e
    rw [auditTag,Bool.and_eq_true]
    exact ⟨grouped_row hi e.1,ih e.2⟩

end V4.Packed
