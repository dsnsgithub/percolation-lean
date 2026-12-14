import SquareSite.V4.Forms

/-! What the small kernel terms certify, in ordinary scalar arithmetic. -/
namespace V4.Packed
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
open Finset
variable {b : Book} {n r i j k t c : ℕ} {f : Nat → Program} {m : ℕ → Mat} {a : Tags}

def tag (a : Tags) (r g j : ℕ) := word 18 j (row a r g)
def ValidRow (a : Tags) (r : ℕ) := ∀ g<10, legalTags (sizes.atN g) (row a r g)
def rowHolds (b : Book) (a : Tags) (m : ℕ → Mat) (r : ℕ) :=
  ValidRow a r ∧ ∀ u<116, ∀ c ∈ m u,
    dot 56 (Nat.shiftRight c 2800) 10 (biasW b a r) ≤ dot 56 c 50 (colW b a r u)

lemma rowGood (hb : Capped b) (x : Batch b) (hr : r<256) : ValidRow x.keys r :=
  fun _ hi => ((x.good hb _ hi).lines _ hr).ids

lemma bias_small (hb : Capped b) (ha : ValidRow a r) (hi : i < 10) :
    biasW b a r i ≤ 24*2^37 :=
  (amount_le hb (ha _ hi) (by decide : 580<1024)).trans (Nat.mul_le_mul_right _ (sizes_le hi))

lemma col_small (hb : Capped b) (ha : ValidRow a r) (ht : t<116) (hi : i<50) :
    colW b a r t i ≤ 24*2^37 := by
  have k : i/5 < 10 := by omega
  have u : location t i < 1024 := by unfold location; omega
  exact (amount_le hb (ha _ k) u).trans (Nat.mul_le_mul_right _ (sizes_le k))


lemma lower_test {X Y : Vec} {B A : ℕ → Vec} (z : positive n X Y c = true)
    (hx : ∀ k<10, X k = pack 112 n (fun s => B s k))
    (hy : ∀ k<50, Y k = pack 112 n (fun s => A s k))
    (lb : ∀ s<n, ∀ k<10, B s k ≤ 24*2^37)
    (ub : ∀ s<n, ∀ k<50, A s k ≤ 24*2^37)
    (hr : r<n) :
    dot 56 (Nat.shiftRight c 2800) 10 (B r) ≤ dot 56 c 50 (A r) := by
  have h₁ := dots_pack 56 112 (c.shiftRight 2800) 10 n X B hx
  have h₂ := dots_pack 56 112 c 50 n Y A hy
  have a (s : ℕ) (hs : s<n) : dot 56 (Nat.shiftRight c 2800) 10 (B s) < 2^(112-1) :=
    lt_of_le_of_lt (dot_bound (B s) (lb s hs)) (by decide)
  have b (s : ℕ) (hs : s<n) : dot 56 c 50 (A s) < 2^(112-1) :=
    lt_of_le_of_lt (dot_bound (A s) (ub s hs)) (by decide)
  rw [positive,h₁,h₂] at z
  exact le_sound (w:=112) (n:=n) (f:=fun i => dot 56 (Nat.shiftRight c 2800) 10 (B i))
    (g:=fun i => dot 56 c 50 (A i)) (by decide) a b z hr

lemma test_values {x : Batch b} (hf : ∀ i, f i = evalM (m i))
    (h : test f a x = true) (ht : t < 116) (hc : c ∈ m t) :
    positive 256 (fun g => get (group x.vals) 256 0 58 (Nat.mul g 5))
      (price (group x.vals) 256 t) c = true := by
  have h' := (Bool.and_eq_true_iff.mp h).2
  unfold ready at h'
  have g := allM_spec h' ht
  rw [hf t,evalM] at g
  exact all_spec g hc

lemma Paid.scalar (hb : Capped b) (hf : ∀ i, f i = evalM (m i))
    (h : Paid b f a) (hr : r<256) : rowHolds b a m r := by
  obtain ⟨x,hx⟩ := h
  rw [← keys_eq x hx]
  refine ⟨rowGood hb x hr,?_⟩
  intro u hu c hc
  exact lower_test (X:=fun g => get (group x.vals) 256 0 58 (Nat.mul g 5))
    (Y:=price (group x.vals) 256 u) (n:=256) (B:=biasW b x.keys)
    (A:=fun i => colW b x.keys i u) (c:=c)
    (test_values hf hx hu hc) (fun _ hk => bias_pack hb x hk)
    (fun _ hk => price_pack hb x hu hk)
    (fun _ hi _ hk => bias_small hb (rowGood hb x hi) hk)
    (fun _ hi _ hk => col_small hb (rowGood hb x hi) hu hk) hr

end V4.Packed
#print axioms V4.Packed.Paid.scalar
