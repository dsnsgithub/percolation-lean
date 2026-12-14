import SquareSite.V4.Addition

namespace V4.Net
open Packed Route
variable {u v : Vec} {i j n r k s : ℕ} {d : Sheet}

def getB (v : Vec) (r i : ℕ) := (v i).testBit r

lemma minus_bit (x y i : ℕ) : (minusBits x y).testBit i = (x.testBit i && !(y.testBit i)) := by
  rw [minusBits,Nat.xor_eq,Nat.land_eq,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

lemma choose_bit (z x y i : ℕ) :
    (choose z x y).testBit i = if z.testBit i then x.testBit i else y.testBit i := by
  simp only [choose,Nat.xor_eq,Nat.land_eq,Nat.testBit_xor,Nat.testBit_and]
  cases z.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

lemma merge_bit (v : Vec) (n i : ℕ) :
    (merge v n).testBit i = true ↔ ∃ k<n, getB v i k = true := by
  induction n with
  | zero => simp [merge]
  | succ n ih =>
    rw [merge,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,hk,e⟩|e)
      · exact ⟨_,by exact Nat.lt_succ_of_lt hk,e⟩
      · exact ⟨n,by omega,e⟩
    · rintro ⟨k,hk,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|rfl
      · exact .inl ⟨_,l,e⟩
      exact .inr e

lemma gt_bit (u v : Vec) (n i : ℕ) :
    (gt u v n).testBit i = true ↔ num (getB v i) n < num (getB u i) n := by
  induction n with
  | zero => simp [gt,num]
  | succ n ih =>
    have a := num_lt (getB v i) n
    have b := num_lt (getB u i) n
    rw [gt,choose_bit,Nat.xor_eq,Nat.testBit_xor,num,num]
    change (if getB u i n ^^ getB v i n then getB u i n else _) = true ↔ _
    cases getB u i n <;> cases getB v i n <;> simp [ih] <;> omega

lemma num_inj {p q : ℕ → Bool} (h : num p n = num q n) (hk : k<n) : p k=q k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := num_lt p n
    have b := num_lt q n
    rw [num,num] at h
    by_cases y : k=n
    · subst k
      cases e : p n <;> cases f : q n <;> simp [e,f] at * <;> omega
    apply ih _ (by omega)
    split at h <;> split at h <;> omega

def rank (v : Vec) (i : ℕ) := num (fun j => (v (revRow j)).testBit i) 675
def Same (u : Vec) (i : ℕ) (v : Vec) (j : ℕ) :=
  ∀ k<675, (u k).testBit i = (v k).testBit j

lemma Same.rank_eq (h : Same u i v j) : rank u i = rank v j := by
  exact num_congr fun k hk => h _ (by unfold revRow; omega)

lemma ascending (h : sorted d = true) (hi : i+1<d.n) :
    rank d.graph i < rank d.graph (i+1) := by
  rw [sorted,Nat.beq_eq] at h
  have e := congrArg (fun x : ℕ => x.testBit (i+1)) h
  have y : Nat.sub (mask d.n) 1 = 2*mask (d.n-1) := by
    change mask d.n - 1 = _
    rw [mask_eq,mask_eq,show d.n=(d.n-1)+1 by omega,pow_succ]
    have := Nat.two_pow_pos (d.n-1)
    rw [show d.n-1+1-1=d.n-1 by omega]
    omega
  rw [Nat.land_eq,Nat.testBit_and,mask_bit,decide_eq_true hi,Bool.and_true,y,
    show 2*mask (d.n-1)=mask (d.n-1) <<< 1 by rw [Nat.shiftLeft_eq,pow_one,mul_comm],Nat.testBit_shiftLeft,decide_eq_true (show i+1≥1 by omega),Bool.true_and,Nat.add_sub_cancel,mask_bit,decide_eq_true (show i<d.n-1 by omega),gt_bit] at e
  have l : getB (fun x => Nat.shiftLeft (d.graph (revRow x)) 1) (i+1) =
      fun x => (d.graph (revRow x)).testBit i := by
    funext x
    rw [getB,Nat.shiftLeft_eq',Nat.testBit_shiftLeft,
      decide_eq_true (show i+1≥1 by omega),Bool.true_and,Nat.add_sub_cancel]
  rw [l] at e
  exact e

lemma increases (h : sorted d = true) (hj : j<d.n) (e : i<j) :
    rank d.graph i < rank d.graph j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have l := ascending h hj
    by_cases f : i=j
    · subst i;exact l
    exact lt_trans (ih (by omega) (by omega)) l

theorem unique_key (h : sorted d = true) (hi : i<d.n) (hj : j<d.n)
    (e : Same d.graph i d.graph j) : i=j := by
  have l := e.rank_eq
  rcases lt_trichotomy i j with a|a|a
  · exact False.elim (ne_of_lt (increases h hj a) l)
  · exact a
  exact False.elim (ne_of_lt (increases h hi a) l.symm)

lemma leading_zero (e : firstEmpty v = true) (hk : k<711) : (v k).testBit 0 = false := by
  rw [firstEmpty,Nat.beq_eq] at e
  have h := congrArg (fun x : ℕ => x.testBit 0) e
  rw [Nat.land_eq,Nat.testBit_and,show (1:ℕ).testBit 0 = true by decide,Bool.and_true,Nat.zero_testBit] at h
  apply Bool.eq_false_iff.mpr
  intro g
  have m := (merge_bit v 711 0).mpr ⟨k,hk,g⟩
  exact Bool.noConfusion (m.symm.trans h)

end V4.Net
