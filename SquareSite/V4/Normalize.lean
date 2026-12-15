import SquareSite.V4.Keys
namespace V4.Net
open Packed Route Planar
noncomputable section
set_option maxHeartbeats 900000
variable {d : Board} {g : Field} {r s t k i j n : ℕ} {u v : Vec}

lemma outA (hi : i<25) :
    g.out s i = Nat.land (g.live s) (choose (g.swapAB s) (keep s g.b i) (keep s g.a i)) := by
  rw [Field.out,ite_eq_left (Nat.ble_eq_true_of_le (by omega)),Field.sortA]
  unfold keep
  split
  · rfl
  simp [choose]

lemma outB (hi : i<25) :
    g.out s (25+i) = Nat.land (g.live s) (choose (g.swapAB s) (keep s g.a i) (keep s g.b i)) := by
  simp only [Field.out,Nat.ble_eq,show ¬ 25+i ≤ 24 by omega,ite_false,
    show 25+i≤49 by omega,ite_true,Nat.add_sub_cancel_left,Field.sortB,keep]
  split
  · rfl
  simp [choose]

lemma outE (hi : i<25) (hj : j<25) : g.out s (50+25*i+j) = g.edge s i j := by
  rw [Field.out,ite_eq_right (by rw [Nat.ble_eq]; omega),ite_eq_right (by rw [Nat.ble_eq];omega),
    show (50+25*i+j-50)/25=i by omega,show (50+25*i+j-50)%25=j by omega]

lemma out_order (g : Field) (s r : ℕ) : cell (g.out s) r 0 25 ≤ cell (g.out s) r 25 25 := by
  have p (i : ℕ) (hi : i<25) := congrArg (fun x : ℕ => x.testBit r) (outA (g:=g) (s:=s) hi)
  have q (i : ℕ) (hi : i<25) := congrArg (fun x : ℕ => x.testBit r) (outB (g:=g) (s:=s) hi)
  simp only [Nat.land_eq,Nat.testBit_and,choose_bit] at p q
  by_cases e : (g.live s).testBit r = true
  · simp only [e,Bool.true_and] at p q
    have z := gt_bit (keep s g.a) (keep s g.b) 25 r
    change (g.swapAB s).testBit r = true ↔ _ at z
    by_cases h : (g.swapAB s).testBit r = true
    · simp only [h,ite_true] at p q
      refine le_of_eq_of_le (num_congr (q:=getB (keep s g.b) r) (fun i hi => ?_)) ?_
      · rw [zero_add]; exact p i hi
      exact le_trans (le_of_lt (z.mp h)) (le_of_eq (num_congr (fun i hi => (q i hi).symm)))
    simp only [h] at p q
    refine le_of_eq_of_le (num_congr (q:=getB (keep s g.a) r) (fun i hi => ?_)) ?_
    · rw [zero_add]; exact p i hi
    exact le_trans (le_of_not_gt (fun e => h (z.mpr e))) (le_of_eq (num_congr (fun i hi => (q i hi).symm)))
  simp only [Bool.eq_false_iff.mpr e,Bool.false_and] at p
  rw [cell_zero (fun i hi => by rw [zero_add]; exact p i hi)]
  exact Nat.zero_le _

lemma Rep.keepSide {m : ℕ → Prop} (h : Rep g r s d)
    (f : ¬d.final → ∀ i, Has s i → ((v i).testBit r = true ↔ m i))
    (hi : i<25) :
    ((g.live s).testBit r && (keep s v i).testBit r) = true ↔ Has s i ∧ d.live s ∧ m i := by
  rw [Bool.and_eq_true,h.live]
  by_cases e : Has s i
  · rw [keep,ite_eq_left e.2]
    exact ⟨fun a => ⟨e,a.1,(f a.1.1 i e).mp a.2⟩,fun a => ⟨a.2.1,(f a.2.1.1 i e).mpr a.2.2⟩⟩
  simp [keep,show ¬bit s i=true from fun t => e ⟨hi,t⟩,e]

lemma Rep.outEdge (h : Rep g r s d) (hi : i<25) (hj : j<25) :
    (g.out s (50+25*i+j)).testBit r = true ↔ d.kept s i j := by
  rw [outE hi hj,Field.edge]
  have ok : (bit s i && bit s j && !(Nat.beq i j) && !(near i j)) = true ↔
      Has s i ∧ Has s j ∧ i≠j ∧ near i j ≠ true := by
    simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq,Has,hi,hj,true_and,ne_eq,and_assoc]
  split
  · rename_i e
    obtain ⟨a,b,ne,nr⟩ := ok.mp e
    simp only [Nat.land_eq,Nat.lor_eq,minus_bit,Nat.testBit_and,Nat.testBit_or,
      Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,h.live,
      Board.kept,a,b,true_and,not_or]
    rw [and_iff_right ne,and_iff_right nr]
    apply and_congr_right
    intro l
    rw [h.group l.1 a b,h.left l.1 i a,h.right l.1 i a,h.left l.1 j b,h.right l.1 j b]
    change (_ ∧ (¬ d.both i ∧ ¬ d.both j) ∧ ¬d.group i j) ↔ _
    exact ⟨fun y => ⟨(h.edge l.1 i j a b ne y.2.1.1 y.2.1.2).mp y.1,
      y.2.1.1,y.2.1.2,y.2.2⟩,fun y => ⟨(h.edge l.1 i j a b ne y.2.1 y.2.2.1).mpr y.1,
      ⟨y.2.1,y.2.2.1⟩,y.2.2.2⟩⟩
  rename_i e
  exact iff_of_false (by simp) fun y => e (ok.mpr ⟨y.1,y.2.1,y.2.2.1,y.2.2.2.1⟩)

lemma Rep.shows (h : Rep g r s d) : Shows (g.out s) r s d := by
  by_cases z : (g.swapAB s).testBit r = true
  · refine .inr ⟨out_order _ _ _,fun i hi => ?_,fun i hi => ?_,fun i hi j hj => ?_⟩
    · rw [outA hi,Nat.land_eq,Nat.testBit_and,choose_bit,ite_eq_left z,Board.live_rev]
      exact h.keepSide h.right hi
    · rw [outB hi,Nat.land_eq,Nat.testBit_and,choose_bit,ite_eq_left z,Board.live_rev]
      exact h.keepSide h.left hi
    rw [Board.kept_rev,h.outEdge hi hj]
  refine .inl ⟨out_order _ _ _,fun i hi => ?_,fun i hi => ?_,fun _ hi _ hj => h.outEdge hi hj⟩
  · rw [outA hi,Nat.land_eq,Nat.testBit_and,choose_bit,ite_eq_right z]
    exact h.keepSide h.left hi
  rw [outB hi,Nat.land_eq,Nat.testBit_and,choose_bit,ite_eq_right z]
  exact h.keepSide h.right hi

end
end V4.Net
