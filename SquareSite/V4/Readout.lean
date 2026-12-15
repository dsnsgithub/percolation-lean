import SquareSite.V4.Numbers
import SquareSite.V4.Secured
import SquareSite.V4.Wholds

namespace V4.Packed
open Net
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {t : Tags} {c : Claim} {b r n w g i j o x : ℕ} {a : Address} {v : Vec} {ids : Nat → Table}

lemma group_match {y : ℕ → Vec} (e : groupMatch x y b n = true) (hj : j<n) :
    matchesBits x (y j) b (18*j) 18 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [groupMatch,Bool.and_eq_true] at e
    by_cases h : j=n
    · subst j; exact e.1
    exact ih e.2 (by omega)

lemma read_group (e : auditTag t b ids a n = true) (hg : g<n) :
    groupMatch (planes (18*sizes.atN g) (t.atN g)) (fun j => Net.atN (ids (a g j))) b
      (sizes.atN g) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [auditTag,Bool.and_eq_true] at e
    by_cases h : g=n
    · subst g; exact e.1
    exact ih e.2 (by omega)

lemma tag_cell (e : auditTag t b ids a 10 = true) (hr : r<256) (hg : g<10) (hj : j<sizes.atN g) :
    cell (Net.atN (ids (a g j))) (256*b+r) 0 18 = tag t r g j := by
  have h := group_match (read_group e hg) hj
  have hw : 18*sizes.atN g ≤ 512 := by interval_cases g <;> decide
  rw [tag,row,subword _ _ _ _ _ hj]
  apply num_eq (word_lt _ _ _)
  intro k hk
  rw [word_bit,decide_eq_true hk,Bool.true_and,zero_add]
  rw [show 18*(sizes.atN g*r+j)+k=18*sizes.atN g*r+(18*j+k) by ring]
  exact (bit_match hw (by omega) hr h hk).symm

lemma label_cell (e : matchesBits (planes 18 x) (fun j => v (o+j)) b 0 18 = true)
    (hr : r<256) : cell v (256*b+r) o 18 = pick x r := by
  apply num_eq (word_lt 18 r x)
  intro k hk
  rw [word_bit,decide_eq_true hk,Bool.true_and]
  simpa only [zero_add] using (bit_match (by decide) (by decide) hr e hk).symm

lemma cost_cell {u : List ℕ} (e : costMatch v b o u n = true) (hr : r<256) (hi : i<n) :
    cell v (256*b+r) (o+12*i) 12 = vecRow (pivotAt u) r i := by
  have z : singleMatch v b (o+12*i) (pivotAt u i) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [costMatch,Bool.and_eq_true] at e
      by_cases h : i=n
      · subst i; exact e.1
      exact ih e.2 (by omega)
  rw [singleMatch,Bool.and_eq_true,Nat.beq_eq,Nat.land_eq,repeat_ok (by decide),mask_eq] at z
  have m : Nat.mul (pack 112 256 (fun _ => 1)) (2^12-1) =
      pack 112 256 (fun _ => 2^12-1) := by
    change pack 112 256 (fun _ => 1) * (2^12-1) = _
    rw [mul_comm,pack_mul];simp
  rw [m] at z
  have bound := masked z.1 112 r
  rw [word_pack (f:=fun _ => 2^12-1) (fun _ _ => by decide) hr] at bound
  refine num_eq (show word 112 r (pivotAt u i) < 2^12 by omega) ?_
  intro k hk
  rw [vecRow,word_bit,decide_eq_true (show k<112 by omega),Bool.true_and]
  simpa only [zero_add] using (bit_match (by decide) (by decide) hr z.2 hk).symm

structure Binds (v : Vec) (i : ℕ) (c : Claim) (r : ℕ) : Prop where
  left : cell v i 0 18 = pick c.a r
  right : cell v i 18 18 = pick c.b r
  low : ∀ j<72, cell v i (36+12*j) 12 = vecRow (pivotAt c.u) r j
  high : ∀ j<72, cell v i (900+12*j) 12 = vecRow (pivotAt c.v) r j

theorem claim_cells (e : auditClaim c b v = true) (hr : r<256) :
    Binds v (256*b+r) c r := by
  rw [auditClaim,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at e
  exact ⟨label_cell (by simpa using e.1.1.1) hr,label_cell e.1.1.2 hr,
    fun _ h => cost_cell e.1.2 hr h,fun _ h => cost_cell e.2 hr h⟩

end V4.Packed
