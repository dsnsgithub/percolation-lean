import SquareSite.V4.Wholds
import SquareSite.V4.Capacity

/-! Exact price bounds for the shared table. -/
namespace V4.Packed
open Finset
set_option exponentiation.threshold 60000
set_option maxRecDepth 4096
variable {x y w n i j d : ℕ}

lemma masked (hx : x &&& y = x) (w j : ℕ) : word w j x ≤ word w j y := by
  have h := congrArg (word w j) hx
  rw [word_land] at h
  exact (le_of_eq h.symm).trans Nat.and_le_right

theorem okRead {p : Parts} (hp : okTree p = true) (i d : ℕ) : okPrice (read i d p) = true := by
  induction d generalizing p with
  | zero =>
    cases p
    · exact hp
    exact (show okPrice 0 = true by decide +kernel)
  | succ d ih =>
    cases p with
    | leaf => exact (show okPrice 0 = true by decide +kernel)
    | branch a b =>
      rw [okTree,Bool.and_eq_true] at hp
      rw [read]
      cases Nat.beq (Nat.land (Nat.shiftRight i d) 1) 0
      · exact ih hp.2
      · exact ih hp.1

def limit (i : ℕ) : ℕ := if i<580 then 2^37-1 else 2^36
lemma limit_le (i : ℕ) : limit i ≤ 2^37 := by
  unfold limit
  split <;> decide

lemma permitted_eq : permitted = pack 56 581 limit := by
  change repeat1 580 56 * mask 37 + (1 <<< (580*56+36)) = _
  rw [repeat_ok (by decide),mask_eq,mul_comm _ (2^37-1),pack_mul,Nat.shiftLeft_eq,one_mul]
  conv_rhs => rw [pack,show (581:ℕ)=580+1 from rfl,sum_range_succ,← pack]
  refine congrArg₂ Nat.add ?_ ?_
  · exact pack_congr fun i hi => by simp [limit,hi]
  rw [pow_add,mul_comm 580,pow_mul,mul_comm _ (2^36)]
  rfl

lemma permitted_small : permitted < 2^(56*581) := by
  rw [permitted_eq]
  exact pack_lt fun i _ => lt_of_le_of_lt (limit_le i) (by decide)

lemma allowed (i : ℕ) : word 56 i permitted ≤ 2^37 := by
  by_cases h : i<581
  · rw [permitted_eq,word_pack (fun i _ => lt_of_le_of_lt (limit_le i) (by decide)) h]
    exact limit_le i
  have u := lt_of_lt_of_le permitted_small (Nat.pow_le_pow_right (by decide)
    (show 56*581 ≤ 56*i by omega))
  rw [word_eq',Nat.div_eq_of_lt u]
  exact Nat.zero_le _

theorem priceBounds (h : okPrice x = true) :
    x < 2^(56*1024) ∧ ∀ j<1024, word 56 j x ≤ 2^37 := by
  rw [okPrice,Nat.beq_eq,Nat.land_eq] at h
  have hu : x ≤ permitted := (le_of_eq h.symm).trans Nat.and_le_right
  exact ⟨lt_of_le_of_lt hu (lt_of_lt_of_le permitted_small
    (Nat.pow_le_pow_right (by decide) (by decide))),fun j _ => (masked h 56 j).trans (allowed j)⟩

theorem cap_book (t : Parts) (h : okTree t = true) :
    Capped (fun i => read i 18 t) := fun i _ => priceBounds (okRead h i 18)

end V4.Packed
