import SquareSite.V4.Copies
namespace V4.Front
open Packed Net Route
set_option maxHeartbeats 700000
variable {v a : Vec} {r n k i j z l : ℕ} {p : Plan}

def sel (a : Vec) (r : ℕ) := ((a 0).testBit r).toNat + 2*((a 1).testBit r).toNat + 4*((a 2).testBit r).toNat
lemma sel_lt (a : Vec) (r : ℕ) : sel a r < 8 := by
  unfold sel
  cases (a 0).testBit r <;> cases (a 1).testBit r <;> cases (a 2).testBit r <;> decide

lemma steer_bit (a f : Vec) (r : ℕ) :
    (steer a f).testBit r = (f (sel a r)).testBit r := by
  simp only [steer,choose_bit,sel]
  cases (a 0).testBit r <;> cases (a 1).testBit r <;> cases (a 2).testBit r <;> rfl

lemma port_bound (o t : ℕ) : portAt o t < 16 := by unfold portAt; dsimp only;split <;> omega

lemma pattern_bit (hi : i<16) (hr : r<65536) :
    (pattern i).testBit r = r.testBit i := by
  have dv : 2^i*2 ∣ 65536 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 2 (show i+1≤16 by omega)
  rw [pattern,minus_bit,mask_bit,decide_eq_true hr,Bool.true_and,shift,one_mul,
    low_bit (Nat.two_pow_pos i) dv hr,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,low_half _ (Nat.two_pow_pos i)]
  omega

lemma fits.find (h : fits p v a) (m : ℕ) (hm : m<65536) :
    ∃ o<8, ∃ r<8484, ∀ t<16, (occupied v t).testBit r=m.testBit (portAt o t) := by
  obtain ⟨r,hr,f⟩ := Checked.fullHit h hm
  refine ⟨sel a m,sel_lt _ _,r,hr,fun t ht => ?_⟩
  rw [f t ht,demand,steer_bit,pattern_bit (port_bound _ _) hm]

def Holds (v : Vec) (r i t : ℕ) := (groupAt v i t).testBit r=true

structure Layout (v : Vec) (r k : ℕ) : Prop where
  small : k≤12
  core : ∀ i<k, ∃ t<16, Holds v r i t ∧
      ∀ u<16, Holds v r i u → t=u ∨ adjacent t u=true
  order : ∀ i<k, ∀ j<k, i<j → ∀ t<16, Holds v r i t → ∀ u<16, Holds v r j u → t<u
  absent : ∀ i<12, ∀ t<16, Holds v r i t → i<k

lemma Layout.opened (e : Layout v r k) {t : ℕ} (ht : t<16) :
    (occupied v t).testBit r = true ↔ ∃ i<k, Holds v r i t := by
  rw [occupied,any_bit]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨i,e.absent i hi t ht h,h⟩,
    fun ⟨i,hi,h⟩ => ⟨i,lt_of_lt_of_le hi e.small,h⟩⟩

lemma Layout.touched (v : Vec) (r i x : ℕ) :
    (seen v i x).testBit r = true ↔ ∃ t<16, Holds v r i t ∧ bit (touch t) x = true := by
  rw [seen,any_bit]
  constructor
  · rintro ⟨t,ht,f⟩
    split at f
    · exact ⟨t,ht,f,by assumption⟩
    simp at f
  rintro ⟨t,ht,h,e⟩
  exact ⟨t,ht,by rw [ite_eq_left e];exact h⟩

lemma layout_sound (e : fullLayout v k l n = true) (hk : k≤12) (h : l≤r) (hr : r<l+n) :
    Layout v r k := by
  have m : (Nat.shiftLeft (mask n) l).testBit r = true := by
    rw [Nat.shiftLeft_eq',Nat.testBit_shiftLeft,decide_eq_true h,Bool.true_and,mask_bit,
      decide_eq_true (by omega)]
  rw [fullLayout,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq,Nat.beq_eq] at e
  have get (x : ℕ) (g : x=0) : x.testBit r=false := by rw [g,Nat.zero_testBit]
  have g := get _ e.1.1
  have w := get _ e.1.2
  have q := get _ e.2
  rw [none_bit] at g
  rw [Nat.land_eq,Nat.testBit_and,m,Bool.true_and,holes,none_bit] at w
  rw [Nat.land_eq,Nat.testBit_and,m,Bool.true_and,none_bit] at q
  refine ⟨hk,?_,?_,?_⟩
  · intro i hi
    have y := g i hi
    rw [minus_bit,m,Bool.true_and,Bool.not_eq_false',any_bit] at y
    obtain ⟨t,ht,u⟩ := y
    rw [hub,minus_bit,Bool.and_eq_true,Bool.not_eq_true',none_bit] at u
    refine ⟨t,ht,u.1,fun b hb c => ?_⟩
    have x := u.2 b hb
    split at x
    · rename_i z
      rwa [Bool.or_eq_true,Nat.beq_eq] at z
    exact False.elim (Bool.noConfusion (c.symm.trans x))
  · intro i _ j hj qij t ht a u hu b
    have y := (none_bit _ _ _).mp (q j hj) i qij
    rw [orderedPair,none_bit] at y
    have x := y u hu
    rw [Nat.land_eq,Nat.testBit_and,show (groupAt v j u).testBit r=true from b,
      Bool.true_and,none_bit] at x
    by_contra f
    have y := x t ht
    rw [ite_eq_left (Nat.ble_eq_true_of_le (by omega))] at y
    exact Bool.noConfusion (a.symm.trans y)
  intro i hi t ht a
  by_contra f
  have y := w i hi
  rw [ite_eq_left (Nat.ble_eq_true_of_le (by omega)),none_bit] at y
  exact Bool.noConfusion (a.symm.trans (y t ht))

end V4.Front
