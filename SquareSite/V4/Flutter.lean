import SquareSite.V4.Weave

namespace V4.Packed

def exchanges (a b p q : ℕ) : Prop :=
    (marked a b p ∧ ¬ (p ≥ b-a ∧ marked a b (p-(b-a))) ∧ q=b-a+p) ∨
    (¬marked a b p ∧ (p ≥ b-a ∧ marked a b (p-(b-a))) ∧ q=p-(b-a)) ∨
    (¬marked a b p ∧ ¬(p ≥ b-a ∧ marked a b (p-(b-a))) ∧ q=p)

theorem exchange_ok (m n w i x p q : ℕ) (hp : p < m*n*w) (ha : 0 < w*2^i)
    (hb : 0 < m*(w*2^i)) (dna : w*2^i*2 ∣ m*n*w) (dnb : m*(w*2^i)*2 ∣ m*n*w)
    (h : exchanges (w*2^i) (m*(w*2^i)) p q) :
    (swap m n w i x).testBit p = x.testBit q := by
  rw [swap_bit m n w i x p hp ha hb dna dnb]
  generalize w*2^i = a at *
  generalize m*a = b at *
  have z (h : ¬ (p ≥ b-a ∧ marked a b (p-(b-a)))) :
      (decide (p ≥ b-a) && ((x.testBit (p-(b-a)) ^^ x.testBit (b-a+(p-(b-a)))) &&
           decide (marked a b (p-(b-a))))) = false := by
    by_cases f : p ≥ b-a
    · simp [show ¬ marked a b (p-(b-a)) from fun e => h ⟨f,e⟩]
    · simp [f]
  rcases h with ⟨h₁,h₂,rfl⟩ | ⟨h₁,⟨h₂,h₃⟩,rfl⟩ | ⟨h₁,h₂,rfl⟩
  · simp only [z h₂,decide_eq_true h₁]
    cases x.testBit p <;> cases x.testBit (b-a+p) <;> rfl
  · rw [Nat.add_sub_of_le h₂]
    simp only [decide_eq_false h₁,decide_eq_true h₂,decide_eq_true h₃,Bool.and_false]
    cases x.testBit p <;> cases x.testBit (p-(b-a)) <;> rfl
  · rw [z h₂]; simp [h₁]

def stage (d r c z : ℕ) :=
  ((r/d*d+c%d)*512 + (c/d*d+r%d))*112+z


variable {a p d r c z : ℕ}
lemma low_half (k : ℕ) (ha : 0 < a) : k%(a*2)<a ↔ k/a%2=0 := by
  rw [← Nat.mod_mul_right_div_self]
  exact ⟨Nat.div_eq_of_lt,fun h => by
    by_contra hn
    have := (Nat.le_div_iff_mul_le ha).mpr (show 1*a ≤ k%(a*2) by omega)
    omega⟩

lemma direct (ha : 0<a) (p : ℕ) :
    marked a (512*a) p ↔ p/a/512%2=0 ∧ p/a%2=1 := by
  rw [marked,low_half _ (by omega),mul_comm 512,← Nat.div_div_eq_div_mul,
    ← not_lt,low_half _ ha]
  omega

lemma indirect (ha : 0<a) (p : ℕ) :
    (p ≥ 512*a-a ∧ marked a (512*a) (p-(512*a-a))) ↔ p/a/512%2=1 ∧ p/a%2=0 := by
  rw [direct ha,show 512*a-a=a*511 by omega,Nat.sub_mul_div]
  have h : p ≥ a*511 ↔ 511 ≤ p/a := by rw [Nat.le_div_iff_mul_le ha,mul_comm]
  rw [h]
  generalize p/a = u
  have A := Nat.mod_mul_right_mod u 2 512
  have B := Nat.mod_mul_right_mod (u-511) 2 512
  omega

def coord (d r c : ℕ) := r/d*d + c%d
lemma coord_lt (hd : 0<d) (dvd : d∣512) (hc : c < 512) (r : ℕ) :
    coord d c r < 512 := by
  obtain ⟨s,hs⟩ := dvd
  have e := Nat.mod_lt r hd
  have f : c/d<s := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm,← hs]; exact hc)
  have g := Nat.mul_le_mul_right d f
  rw [Nat.succ_mul,mul_comm s d,← hs] at g
  unfold coord
  omega

lemma coord_bit (hd : 0<d) (r c : ℕ) : coord (d*2) r c/d%2=c/d%2 := by
  rw [coord,mul_comm (r/(d*2)),mul_assoc,mul_comm d 2]
  rw [add_comm,Nat.add_mul_div_left _ _ hd,Nat.add_mul_mod_self_left,Nat.mod_mul_left_div_self,Nat.mod_mod]

lemma pair_bit (hd : 0<d) (dvd : d*2∣512) (hc : c < 512) (hz : z<112) (r : ℕ) :
    let p := stage (d*2) r c z
    p/(112*d)/512%2=c/d%2 ∧ p/(112*d)%2=r/d%2 := by
  let x := coord (d*2) r c
  let y := coord (d*2) c r
  have hy : y < 512 := coord_lt (by omega) dvd hc r
  change ((x*512+y)*112+z)/(112*d)/512%2 = _ ∧ ((x*512+y)*112+z)/(112*d)%2 = _
  rw [add_comm _ z,← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt hz,zero_add]
  constructor
  · rw [Nat.div_div_eq_div_mul,mul_comm d 512,← Nat.div_div_eq_div_mul,add_comm,
      Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hy,zero_add]
    exact coord_bit hd _ _
  · rw [← Nat.mod_mul_right_div_self]
    have he : (x*512+y)%(d*2)=y%(d*2) := by
      obtain ⟨n,h⟩ := dvd
      rw [add_comm,h,← mul_assoc,mul_comm x, mul_assoc,Nat.add_mul_mod_self_left]
    rw [he,Nat.mod_mul_right_div_self]
    exact coord_bit hd _ _

lemma split_digit (d r : ℕ) :
    r % (d*2) = r%d+d*(r/d%2) := by
  have h := Nat.mod_add_div (r%(d*2)) d
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  exact h.symm

lemma coord_step (d r c : ℕ) : coord (d*2) r c + d*(r/d%2) =
    coord d r c + d*(c/d%2) := by
  have a := Nat.mod_add_div r (d*2)
  have b := Nat.mod_add_div r d
  rw [split_digit] at a
  rw [coord,coord,split_digit,mul_comm (r/(d*2)),mul_comm (r/d)]
  omega

theorem stage_exchange (hd : 0<d) (dvd : d*2∣512) (hc : c < 512) (hz : z<112) (r : ℕ) :
    exchanges (112*d) (512*(112*d)) (stage (d*2) r c z) (stage d r c z) := by
  have ha : 0 < 112*d := by omega
  obtain ⟨h₁,h₂⟩ := pair_bit hd dvd hc hz r
  unfold exchanges
  rw [direct ha,indirect ha,h₁,h₂]
  have hr := coord_step d r c
  have hs := coord_step d c r
  have step : stage (d*2) r c z + (512*112*d)* (r/d%2) + 112*d*(c/d%2)
    = stage d r c z + (512*112*d)*(c/d%2)+112*d*(r/d%2) := by
    unfold coord at hr hs
    unfold stage
    rw [mul_assoc _ d (r/d%2),mul_assoc _ d (c/d%2),
        mul_assoc _ d (c/d%2),mul_assoc _ d (r/d%2)]
    omega
  rcases (show r/d%2=0 ∨ r/d%2=1 by omega) with h|h <;>
    rcases (show c/d%2=0 ∨ c/d%2=1 by omega) with k|k <;>
    norm_num [h,k] at step ⊢ <;> omega

theorem trans_bit (i r c z : ℕ) (hi : i ≤ 8) (hr : r < 256) (hc : c < 512) (hz : z < 112) (x : ℕ) :
    (transpose 512 256 112 x i).testBit (stage (2^i) r c z) =
      x.testBit ((r*512+c)*112+z) := by
  induction i with
  | zero => simp [transpose,stage,Nat.mod_one]
  | succ i ih =>
    rw [transpose,pow_succ]
    have dvd : 2^i*2∣512 := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow 2 (show i+1 ≤ 9 by omega)
    have e := Nat.two_pow_pos i
    have h₁ : 0 < 112*2^i := by omega
    have h₂ : 0 < 512*(112*2^i) := by omega
    have bound : stage (2^i*2) r c z < 512*256*112 := by
      have a : 2^i*2 ∣ 256 := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow 2 hi
      have b : coord (2^i*2) r c < 256 := by
        obtain ⟨s,hs⟩ := a
        have g := Nat.mod_lt c (by omega : 0 < 2^i*2)
        have f : r/(2^i*2)<s := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm,← hs]; exact hr)
        have l := Nat.mul_le_mul_right (2^i*2) f
        rw [Nat.succ_mul,mul_comm s _,← hs] at l
        unfold coord
        omega
      have u := coord_lt (by omega) dvd hc r
      unfold coord at b u
      unfold stage
      omega
    have hi' : i ≤ 7 := by omega
    have d₁ : 112*2^i*2 ∣ 512*256*112 := by interval_cases i <;> decide
    have d₂ : 512*(112*2^i)*2 ∣ 512*256*112 := by interval_cases i <;> decide
    exact (exchange_ok 512 256 112 i _ _ _ bound h₁ h₂ d₁ d₂ (stage_exchange e dvd hc hz r)).trans
      (ih (by omega))

end V4.Packed
