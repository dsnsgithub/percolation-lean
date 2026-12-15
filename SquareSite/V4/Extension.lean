import SquareSite.V4.Assignments
namespace V4.Front
open Packed Net Route
set_option maxHeartbeats 750000

variable {R : Relation} {d : ListDB} {r k n o i j : ℕ}

lemma not_barred {e : ℕ → Vec} {p : ℕ → ℕ → Prop}
    (h : Outer n p) (hk : k<n) (hk' : ∀ i<k, ∀ j<k, (e i j).testBit r = true ↔ p i j)
    (hi : i<k) (x : p i k) : (barred e k i).testBit r = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,barred,any_bit]
  rintro ⟨a,ha,y⟩
  rw [minus_bit,Bool.and_eq_true,Bool.not_eq_true',any_bit] at y
  obtain ⟨⟨c,hc,e₁⟩,e₂⟩ := y
  split at e₁
  · rename_i t
    rw [Nat.ble_eq] at t
    exact Bool.noConfusion (((hk' _ (by omega) _ hi).mpr
      (h a i c k ha t hc hk ((hk' _ (by omega) _ hc).mp e₁) x)).symm.trans e₂)
  simp at e₁

lemma allow_size (h : (d.available k o).testBit r = true) : r<d.n := by
  rw [ListDB.available,minus_bit,Bool.and_eq_true] at h
  have y := h.1
  split at y
  · rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true] at y
    simpa only [ListDB.ones,mask_bit,decide_eq_true_eq] using y.1
  split at y
  · rw [minus_bit,Bool.and_eq_true] at y
    simpa only [ListDB.ones,mask_bit,decide_eq_true_eq] using y.1
  simpa only [ListDB.ones,mask_bit,decide_eq_true_eq] using y

lemma exact_size (h : (d.exactAt k o).testBit r = true) : r<d.n := by
  rw [ListDB.exactAt,minus_bit,Bool.and_eq_true] at h
  simpa only [ListDB.ones,mask_bit,decide_eq_true_eq] using h.1

lemma Reads.allowed (e : Reads d r k R) (hr : r<d.n)
    (ho : o<k+3) (hm : Choice R k o) (x : Admits R n) (hk : k<n) :
    (d.available k o).testBit r = true := by
  have ones : d.ones.testBit r = true := by rw [ListDB.ones,mask_bit,decide_eq_true hr]
  rw [ListDB.available,minus_bit,Bool.and_eq_true,Bool.not_eq_true',none_bit]
  constructor
  · split
    · rename_i h
      obtain ⟨j,hj,a⟩ := x.first k hk (hm.b.mp (Nat.beq_eq.mp h))
      rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true,any_bit]
      exact ⟨ones,j,hj,(e.a _ hj).mpr a⟩
    split
    · rename_i h
      rw [Nat.ble_eq] at h
      rw [minus_bit,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,e.mark (by omega)]
      exact ⟨ones,hm.mark h⟩
    exact ones
  intro i hi
  rw [Nat.lor_eq,Nat.land_eq,Nat.land_eq,Nat.testBit_or,Bool.or_eq_false_iff,Nat.testBit_and,
    Nat.testBit_and]
  constructor
  · cases y : (d.similar o i).testBit r
    · rfl
    exact not_barred x.normal hk e.eq hi ((e.similar ho hm hi).mp y)
  cases y : (if Nat.beq o 1 || Nat.beq o 2 then d.M i else d.similar o i).testBit r
  · rfl
  exact not_barred x.merged hk (fun _ hi _ hj => e.joint hi hj) hi ((e.joins ho hm hi x hk).mp y)

lemma diag (d : ListDB) (r i : ℕ) (hr : r<d.n) : (d.E i i).testBit r = true := by
  simp [ListDB.E,ListDB.ones,mask_bit,hr]

lemma symm (d : ListDB) (i j : ℕ) : d.E j i=d.E i j := by
  simp only [ListDB.E,Nat.beq_eq,Nat.ble_eq]
  split_ifs <;> first | rfl | omega

lemma xor_off {x y r : ℕ} : (Nat.xor x y).testBit r = false ↔ x.testBit r=y.testBit r := by
  rw [Nat.xor_eq,Nat.testBit_xor]
  cases x.testBit r <;> cases y.testBit r <;> simp

lemma Reads.longer (e : Reads d r k R) (hr : r<d.n)
    (ho : o<k+3) (hm : Choice R k o) (x : Admits R n) (hk : k<n)
    (ok : (d.exactAt k o).testBit r = true) : Reads d r (k+1) R := by
  rw [ListDB.exactAt,minus_bit,Bool.and_eq_true,Bool.not_eq_true',Nat.lor_eq,Nat.testBit_or,
    Bool.or_eq_false_iff,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_false_iff,xor_off,xor_off,none_bit] at ok
  have ones : d.ones.testBit r = true := by rw [ListDB.ones,mask_bit,decide_eq_true hr]
  have p (j) (h : j<k) : (d.E k j).testBit r = true ↔ R.eq j k := by
    rw [xor_off.mp (ok.2.2 j h),e.similar ho hm h]
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact e.a _ l
    rw [ok.2.1.1,← hm.a]
    simp only [Nat.beq_eq]
    split <;> simp_all only [Nat.zero_testBit,Bool.false_eq_true]
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact e.b _ l
    rw [ok.2.1.2,← hm.b]
    simp only [Nat.beq_eq]
    split <;> simp_all only [Nat.zero_testBit,Bool.false_eq_true]
  intro i hi j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with g|rfl
  · exact e.eq _ l _ g
  · rw [symm d _ _,p _ l]
  · rw [p _ g]
    exact ⟨x.symm j (by omega) _ hk,x.symm _ hk j (by omega)⟩
  exact iff_of_true (diag _ _ _ hr) (x.refl _ hk)

end V4.Front
