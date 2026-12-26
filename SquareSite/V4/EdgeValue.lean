import SquareSite.V4.EdgeCert
namespace V4.Packed
open Finset
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 700000
variable {a : Bool} {k : Step} {z : ℝ} {b : Book} {n s r t : ℕ} {c : Claim}

def ord (s : ℕ) (a : Bool) := s*2 + if a then 0 else 1
def ctrl (b : Book) (s : ℕ) (a : Bool) (id j : ℕ) :=
  word 56 (2*(s*5+j)+(if a then 0 else 1)) (b id)
def fee (b : Book) (s : ℕ) (z : ℝ) (a : Bool) (id : ℕ) :=
  (mix (ctrl b s a id) (bar z) 5 - (word 56 580 (b id):ℝ)) / 2^38
def driftSign (s : ℕ) : ℝ := if s≤40 then -1 else 1

lemma fee_empty (h : b 0 = 0) (s : ℕ) (z : ℝ) (a : Bool) : fee b s z a 0 = 0 := by
  simp [fee,mix,ctrl,h,word_eq]

lemma bar_pos (hz : z ∈ Set.Icc (0:ℝ) 1) (j : ℕ) : 0 ≤ bar z j :=
  mul_nonneg (Nat.cast_nonneg _) (basis_nonneg hz _ _)

lemma fee_size (hb : Capped b) (hs : s<58) (hz : z ∈ Set.Icc (0:ℝ) 1) (a : Bool)
    (hn : n<200102) : |fee b s z a n| ≤ 1 := by
  have e := (hb n hn).2
  have bias : (word 56 580 (b n):ℝ) ≤ 2^37 := by exact_mod_cast e 580 (by decide)
  have lo : 0 ≤ mix (ctrl b s a n) (bar z) 5 :=
    sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (bar_pos hz i)
  have hi : mix (ctrl b s a n) (bar z) 5 ≤ 2^37 := by
    calc
      _ ≤ ∑ i ∈ range 5, 2^37*bar z i := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (bar_pos hz i)
        have h := mem_range.mp hi
        have q : ctrl b s a n i ≤ 2^37 := e _ (by split <;> omega)
        exact_mod_cast q
      _ = _ := by rw [← mul_sum,bar_sum,mul_one]
  rw [fee,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (word 56 580 (b n))]

lemma mix_add (x y : Vec) (v : ℕ → ℝ) (n : ℕ) :
    mix (fun j => x j + y j) v n = mix x v n + mix y v n := by
  simp [mix,Nat.cast_add,add_mul,sum_add_distrib]

lemma fee_pair (b : Book) (s r : ℕ) (z : ℝ) (c : Claim) :
    fee b s z true (pick c.a r) + fee b s z false (pick c.b r) =
    (mix (joint b c.a c.b r s) (bar z) 5 - mix (flat b c.a c.b r) (bar z) 5)/2^38 := by
  have h : joint b c.a c.b r s = fun i =>
      ctrl b s true (pick c.a r) i + ctrl b s false (pick c.b r) i := rfl
  have g : mix (flat b c.a c.b r) (bar z) 5 =
      (word 56 580 (b (pick c.a r)) : ℝ) + word 56 580 (b (pick c.b r)) := by
    rw [mix]
    simp only [flat,← mul_sum,bar_sum,mul_one,Nat.cast_add]
  rw [fee,fee,h,g,mix_add]
  ring

def pivotValue (k : Step) (z : ℝ) (a : Bool) (p : Vec) :=
  mix p (fun i => mass k z a 7 8 (i/9) (i%9)) 72

def edgePays (k : Step) (s : ℕ) (z : ℝ) (b : Book) (c : Claim) (r : ℕ) : Prop :=
    fee b s z true (pick c.a r) + fee b s z false (pick c.b r) ≤
    -driftSign s * pivotValue k z true (vecRow (pivotAt c.u) r) +
    driftSign s * k.path.slope z * pivotValue k z false (vecRow (pivotAt c.v) r)

theorem secured_pays {f : ℕ → EdgeProg} {m : ℕ → Mat}
    (hb : Capped b) (hf : ∀ i, f i = edgeM (m i)) (ht : Secured b f c)
    (hk : k.Valid) (hs : s<58) (h : checkH k (Nat.ble s 40) (m s) = true)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : r<256) : edgePays k s z b c r := by
  have v := edge_cost (p:=vecRow (pivotP c s) r) (q:=vecRow (pivotQ c s) r)
    (x:=joint b c.a c.b r s) (d:=flat b c.a c.b r) hk h hz
    (fun _ hc th => ht.scalar hb hf hr hs hc th)
  have w (a : Bool) (p : Vec) : mix p (capacity k z a) 72 =
      pivotValue k z a p * (if a then 1 else k.path.slope z) :=
    mix_mul p _ _ _
  rw [edgePays,fee_pair]
  rw [w,w] at v
  unfold pivotP pivotQ at v
  by_cases e : s≤40
  · rw [Nat.ble_eq_true_of_le e] at v
    simp [driftSign,e] at v ⊢
    linarith
  · have y : Nat.ble s 40 = false := Bool.eq_false_iff.mpr (fun t => e (Nat.le_of_ble_eq_true t))
    rw [y] at v
    simp [driftSign,e] at v ⊢
    linarith

end
end V4.Packed
