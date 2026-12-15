import SquareSite.V4.Spectrum

/-! The two physical site probabilities and the speed along a segment. -/
namespace V4.Packed
noncomputable section
set_option maxHeartbeats 1200000
variable {k : Step}

def Step.start (k : Step) : Node := ⟨k.s,k.b,k.c⟩
def Step.stop (k : Step) : Node := ⟨k.t,k.e,k.d⟩
def Step.path (k : Step) := arc k.u k.start k.stop
def Step.Valid (k : Step) := 0 < k.u ∧ joined k.u k.start k.stop

lemma lin_spec (a b : ℕ) (z : ℝ) :
    Spec z 1 (lin a b) (a*(1-z)+b*z) := by
  have h := (mono_spec (by decide : 0≤1) a z).add (mono_spec (le_refl 1) b z)
  unfold lin
  simpa [basis] using h

lemma quad_spec (a b c : ℕ) (z : ℝ) :
    Spec z 2 (quad a b c) (a*(1-z)^2+b*(z*(1-z))+c*z^2) := by
  have h := ((mono_spec (by decide : 0≤2) a z).add (mono_spec (by decide : 1≤2) b z)).add
    (mono_spec (le_refl 2) c z)
  have q : quad a b c = fun i => a*i^0+b*i^1+c*i^2 := by
    funext i
    unfold quad
    ring
  rw [q]
  simpa [basis] using h

lemma elevate_spec (z : ℝ) (n : ℕ) : Spec z n (fun i => (1+i)^n) 1 := by
  have a : Spec z 1 (fun i => 1+i) 1 := by
    have g := lin_spec 1 1 z
    unfold lin at g
    simpa using g
  simpa using a.pow n

lemma Step.Valid.physical (h : k.Valid) : k.s ≤ k.t ∧ k.t ≤ k.u ∧
    k.b ≤ k.u ∧ k.e ≤ k.u ∧ 2*k.u*k.b+(k.t-k.s)*k.c ≤ 2*k.u^2 := by
  obtain ⟨hu,h⟩ := h
  simp only [joined,Node.ok,Step.start,Step.stop] at h
  have um : 2*k.u*k.e ≤ 2*k.u^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.sub_mul]
  have jt := h.2.2.2.2
  simp only [mul_add] at jt
  have sc : k.s*k.c ≤ k.t*k.c := Nat.mul_le_mul_right _ (by omega)
  have : k.s*k.d ≤ k.t*k.d := Nat.mul_le_mul_right _ (by omega)
  omega

def Step.p (k : Step) (z : ℝ) (a : Bool) :=
  if a then 1-k.path.time z else k.path.rate z
def selectP (x : ℝ) (op : Bool) := if op then x else 1-x
def deg (a : Bool) : ℕ := if a then 1 else 2

lemma Step.Valid.velocity (h : k.Valid) (z : ℝ) :
    Spec z 1 (lin k.c k.d) (k.u * k.path.slope z) := by
  have hu : (k.u:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  convert lin_spec k.c k.d z using 1
  simp only [Step.path,arc,Arc.slope,Node.slope,Step.start,Step.stop]
  field_simp
  ring

lemma Step.Valid.specA (h : k.Valid) (z : ℝ) (op : Bool) :
    Spec z 1 (k.A op) (k.u*selectP (k.p z true) op) := by
  obtain ⟨s,t,_⟩ := h.physical
  have hu : (k.u:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  cases op <;> unfold Step.A <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · convert lin_spec k.s k.t z using 1
    simp only [selectP,Step.p,Step.path,arc,Arc.time,Node.time,Step.start,Step.stop,
      Bool.false_eq_true,ite_true,ite_false]
    field_simp
    ring
  · convert lin_spec (k.u-k.s) (k.u-k.t) z using 1
    simp only [selectP,Step.p,Step.path,arc,Arc.time,Node.time,Step.start,Step.stop,ite_true,
      Nat.cast_sub (s.trans t),Nat.cast_sub t]
    field_simp
    ring

lemma Spec.value {z a b : ℝ} {d : ℕ} {f : Vec} (h : Spec z d f a) (e : b=a) : Spec z d f b := e.symm ▸ h

lemma Step.Valid.specB (h : k.Valid) (z : ℝ) (op : Bool) :
    Spec z 2 (k.B op) ((k.u:ℝ)^2 * selectP (k.p z false) op) := by
  have hu : (k.u:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  obtain ⟨s,_,b,e,g⟩ := h.physical
  have J := h.2.2.2.2.2
  simp only [Step.start,Step.stop] at J
  have j : 2*(k.u:ℝ)*k.e+k.s*(k.c+(k.d:ℝ)) =
      2*(k.u:ℝ)*k.b+k.t*(k.c+(k.d:ℝ)) := by exact_mod_cast J
  have w : (k.u:ℝ)*k.e = k.u*k.b+((k.t:ℝ)-k.s)*(k.c+(k.d:ℝ))/2 := by linarith
  cases op <;> unfold Step.B <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    refine (quad_spec _ _ _ z).value ?_
  all_goals
    simp only [selectP,Step.p,Step.path,arc,Arc.rate,Node.time,Node.rate,Node.slope,Step.start,Step.stop,
      Bool.false_eq_true,ite_true,ite_false,Nat.cast_sub s,Nat.cast_sub b,Nat.cast_sub e,Nat.cast_sub g,
      Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    linarith only [congrArg (fun a => a*z^2) w]

end
end V4.Packed
