import SquareSite.V4.Routes
import SquareSite.V4.Concat

namespace V4.Route
open Packed
variable {p : Plan} {s : Switch} {n k i j u v : ℕ}
def idx (s : Switch) (i : ℕ) :=
  if s.2.testBit i then s.1+i
  else if i≥s.1 ∧ s.2.testBit (i-s.1) then i-s.1 else i

def access : Plan → ℕ → ℕ
  | [], i => i
  | s::ss, i => access ss (idx s i)

lemma separate (h : safe s = true) (hi : s.2.testBit i = true) : s.2.testBit (s.1+i) = false := by
  rw [safe,Nat.beq_eq,Nat.land_eq,Nat.shiftLeft_eq'] at h
  have g := congrArg (fun x : ℕ => x.testBit (s.1+i)) h
  simpa [Nat.testBit_and,Nat.testBit_shiftLeft,hi] using g

lemma lower (h : safe s = true) (hi : s.2.testBit i = true) :
    ¬ (i≥s.1 ∧ s.2.testBit (i-s.1)) := by
  rintro ⟨h₁,h₂⟩
  have u := separate h h₂
  rw [Nat.add_sub_of_le h₁,hi] at u
  contradiction

lemma idx_twice (h : safe s = true) (i : ℕ) : idx s (idx s i) = i := by
  by_cases t : s.2.testBit i = true
  · have f := separate h t
    simp [idx,t,f]
  by_cases g : i≥s.1 ∧ s.2.testBit (i-s.1)
  · rw [show idx s i = i-s.1 by rw [idx,ite_eq_right t,ite_eq_left g],idx,ite_eq_left g.2,Nat.add_sub_of_le g.1]
  simp [idx,t,g]

lemma perm (h : proper p = true) : Function.Bijective (access p) := by
  induction p with
  | nil => exact Function.bijective_id
  | cons s ss ih =>
    rw [proper,Bool.and_eq_true] at h
    exact (ih h.2).comp (Function.Involutive.bijective (idx_twice h.1))

lemma knob_bit (h : safe s = true) (x i : ℕ) : (knob s x).testBit i = x.testBit (idx s i) := by
  simp only [knob,Nat.xor_eq,Nat.land_eq,Nat.shiftRight_eq',Nat.shiftLeft_eq',
    Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases t : s.2.testBit i = true
  · have e : (decide (i ≥ s.1) && s.2.testBit (i-s.1)) = false := by
      apply Bool.eq_false_iff.mpr
      simp only [ne_eq,Bool.and_eq_true,decide_eq_true_eq]
      exact lower h t
    rw [idx,ite_eq_left t,← Bool.and_assoc,e]
    simp [t]
  have t' := Bool.eq_false_iff.mpr t
  by_cases g : i ≥ s.1 ∧ s.2.testBit (i-s.1)
  · rw [idx,ite_eq_right t,ite_eq_left g,Nat.add_sub_of_le g.1]
    simp only [t',Bool.false_and,Bool.xor_false,decide_eq_true g.1,g.2,Bool.true_and]
    cases x.testBit i <;> cases x.testBit (i-s.1) <;> rfl
  have e : (decide (i ≥ s.1) && s.2.testBit (i-s.1)) = false := by
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq,Bool.and_eq_true,decide_eq_true_eq]
    exact g
  rw [idx,ite_eq_right t,ite_eq_right g,← Bool.and_assoc,e]
  simp [t']

lemma moved (h : proper p = true) (x i : ℕ) :
    (move p x).testBit i = x.testBit (access p i) := by
  induction p generalizing i with
  | nil => rfl
  | cons s ss ih =>
    rw [proper,Bool.and_eq_true] at h
    rw [move,knob_bit h.1,ih h.2,access]

lemma equal_back (h : backs u v = true) (hi : u.testBit (i+1) = true) :
    v.testBit (i+1) = v.testBit i := by
  rw [backs,Nat.beq_eq] at h
  have t := congrArg (fun x : ℕ => x.testBit (i+1)) h
  simp only [Nat.land_eq,Nat.xor_eq,Nat.shiftLeft_eq',Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_shiftLeft,hi,Bool.true_and,Nat.zero_testBit,show i+1-1=i by omega,
    decide_eq_true (show i+1≥1 by omega)] at t
  cases x : v.testBit (i+1) <;> cases y : v.testBit i <;> simp_all

lemma descend (h0 : u.testBit 0 = false) (i : ℕ) :
    ∃ l, u.testBit l = false ∧ ∀ x, backs u x = true → x.testBit i = x.testBit l := by
  induction i with
  | zero => exact ⟨0,h0,fun _ _ => rfl⟩
  | succ i ih =>
    cases h : u.testBit (i+1)
    · exact ⟨_,h,fun _ _ => rfl⟩
    obtain ⟨l,h₁,h₂⟩ := ih
    exact ⟨l,h₁,fun x hx => (equal_back hx h).trans (h₂ x hx)⟩

variable {a : Info} {f g : ℕ → ℕ}

lemma onbit (h : proper a.plan = true) (x y i : ℕ) : (a.on x y).testBit i =
    ((decide (access a.plan i<a.n) && x.testBit (access a.plan i)) ||
     (decide (access a.plan i≥a.n) && y.testBit (access a.plan i-a.n))) := by
  rw [Info.on,moved h,Nat.lor_eq,Nat.testBit_or,Nat.land_eq,mask_eq,
    Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,Nat.shiftLeft_eq',Nat.testBit_shiftLeft]

lemma flagbit (h : proper a.plan = true) (i : ℕ) :
    a.flag.testBit i = (decide (access a.plan i≥a.n) && a.need.testBit (access a.plan i-a.n)) := by
  rw [Info.flag,moved h,Nat.shiftLeft_eq',Nat.testBit_shiftLeft]

theorem hit (h : a.ok = true) (hi : a.need.testBit i = true) :
    ∃ j, j < a.n ∧ a.source.testBit j = true ∧
      ∀ x y, a.pair x y = true → x.testBit j = y.testBit i := by
  rw [Info.ok,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨hp,_⟩,h₀⟩,hq⟩ := h
  obtain ⟨k,hk⟩ := (perm hp).surjective (a.n+i)
  have fn (x y : ℕ) : (a.on x y).testBit k = y.testBit i := by simp [onbit hp,hk]
  have z : a.flag.testBit 0 = false := by
    have e := congrArg (fun x : ℕ => x.testBit 0) h₀
    simpa [Nat.land_eq,Nat.testBit_and] using e
  obtain ⟨l,hl,e⟩ := descend z k
  have start := ((fn a.source a.need).symm.trans (e _ hq)).symm.trans hi
  rw [onbit hp] at start
  rw [flagbit hp] at hl
  rw [hl,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at start
  refine ⟨_,start.1,start.2,?_⟩
  intro x y hxy
  have v := ((fn x y).symm.trans (e _ hxy)).symm
  simpa [onbit hp,start.1,not_le.mpr start.1] using v

lemma Included.hit (h : Included a f g n) (hi : a.need.testBit i = true) :
    ∃ j, j < a.n ∧ a.source.testBit j = true ∧
      ∀ k < n, (f k).testBit j = (g k).testBit i := by
  obtain ⟨j,b,t,e⟩ := Route.hit h.1 hi
  exact ⟨j,b,t,fun k hk => e _ _ (h.2 k hk)⟩

end V4.Route
