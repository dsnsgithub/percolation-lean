import SquareSite.V4.CapProof
namespace V4.Packed
set_option maxHeartbeats 600000
set_option exponentiation.threshold 60000
open Finset
variable {b : Book} {i j r s k n : ℕ}

abbrev Single (b : Book) := Box b 1 256
def pick (ids r : ℕ) := word 18 r ids

lemma Single.bound (hb : Capped b) (a : Single b) (hr : r<256) :
    pick a.key r < 200102 := by
  have y := ((a.built.correct hb (by decide)).lines r hr).ids 0 (by decide)
  have H := word_lt 18 r a.key
  exact lt_of_eq_of_lt (word_zero H).symm y

lemma Single.value (hb : Capped b) (a : Single b) (hr : r<256) (hj : j<1024) :
    word 56 j (word 57344 r a.val) = word 56 j (b (pick a.key r)) := by
  have e := ((a.built.correct hb (by decide)).lines r hr).read hb (by decide) hj
  rw [e,amount,range_one,sum_singleton]
  have h := word_zero (word_lt 18 r a.key)
  exact congrArg (fun z => word 56 j (b z)) h

theorem field_pack (hb : Capped b) (a : Single b) (q j : ℕ)
    (hq : q=0 ∨ q=56) (hj : j<512) :
    fieldAt (plane a.val) q j =
      pack 112 256 (fun r => word 56 (2*j+q/56) (b (pick a.key r))) := by
  unfold fieldAt
  rw [packed (half_lt 256 _ q)]
  apply pack_congr
  intro r hr
  refine Eq.trans ?_ (Single.value hb a hr (by omega))
  let t : Tags := ⟨a.val,0,0,0,0,0,0,0,0,0⟩
  change word 112 r (half 256 (read (j%256*2+j/256) 9 (columns t 0)) q) =
      word 56 (2*j+q/56) (word (56*1024) r a.val)
  rw [subword _ _ _ _ _ (by omega)]
  apply Nat.eq_of_testBit_eq
  intro z
  rw [word_bit,word_bit]
  by_cases hz : z<56
  · rw [half_bit _ _ _ hr (by omega)]
    simp only [hz,show z<112 by omega,decide_true,Bool.true_and,Bool.and_true]
    rw [show q+(112*r+z)=112*r+(q+z) by omega,col_bit t 0 hj hr (by omega)]
    change a.val.testBit _ = a.val.testBit _
    congr 1
    omega
  by_cases h : z < 112
  · rw [half_bit _ _ _ hr h]; simp [hz]
  simp [h,hz]

def joint (b : Book) (ids rev r s k : ℕ) :=
  word 56 (2*(s*5+k)) (b (pick ids r)) + word 56 (2*(s*5+k)+1) (b (pick rev r))

def flat (b : Book) (ids rev r : ℕ) (_ : ℕ) :=
  word 56 580 (b (pick ids r)) + word 56 580 (b (pick rev r))

lemma combined_eq (hb : Capped b) (a e : Single b) (hs : s<58) (hk : k<5) :
    combined (plane a.val) (plane e.val) s k =
      pack 112 256 (fun r => joint b a.key e.key r s k) := by
  change fieldAt (plane a.val) 0 (s*5+k) + fieldAt (plane e.val) 56 (s*5+k) = _
  rw [field_pack hb a _ _ (by decide) (by omega),field_pack hb e _ _ (by decide) (by omega),pack_add]
  rfl

lemma baseline_eq (hb : Capped b) (a e : Single b) (k : ℕ) :
    baseline (plane a.val) (plane e.val) k =
      pack 112 256 (fun r => flat b a.key e.key r k) := by
  change fieldAt (plane a.val) 0 290 + fieldAt (plane e.val) 0 290 = _
  rw [field_pack hb a _ _ (by decide) (by decide),field_pack hb e _ _ (by decide) (by decide),pack_add]
  rfl

lemma combined_max (hb : Capped b) (a e : Single b) (hr : r<256) (hs : s<58) (hk : k<5) :
    joint b a.key e.key r s k ≤ 2^38 :=
  Nat.add_le_add ((hb _ (Single.bound hb a hr)).2 _ (by omega))
    ((hb _ (Single.bound hb e hr)).2 _ (by omega))

lemma baseline_max (hb : Capped b) (a e : Single b) (hr : r<256) (k : ℕ) :
    flat b a.key e.key r k ≤ 2^38 :=
  Nat.add_le_add ((hb _ (Single.bound hb a hr)).2 _ (by decide))
    ((hb _ (Single.bound hb e hr)).2 _ (by decide))

end V4.Packed
