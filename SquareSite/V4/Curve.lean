import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Integer knots with a common denominator. The slope itself is a rate
per unit of the physical variable, not per unit of the segment parameter. -/

namespace V4
open Set
structure Node where
  s : ℕ
  b : ℕ
  c : ℕ
  deriving Repr, DecidableEq

structure Track where
  unit : ℕ
  first : Node
  middle : List Node
  last : Node
  deriving Repr

def Node.ok (u : ℕ) (x : Node) : Prop :=
  5*x.s ≤ 3*u ∧ 2*u ≤ 5*x.b ∧ 5*x.b ≤ 3*u ∧ 0 < x.c ∧ x.c < 2*u

instance (u : ℕ) (x : Node) : Decidable (Node.ok u x) := by
  unfold Node.ok
  infer_instance

/-- Exact trapezoid law for the integral of a linear slope. -/
def joined (u : ℕ) (x y : Node) : Prop :=
  x.ok u ∧ y.ok u ∧ x.s < y.s ∧ x.b < y.b ∧
  2*u*y.b + x.s*(x.c+y.c) = 2*u*x.b + y.s*(x.c+y.c)

instance (u : ℕ) (x y : Node) : Decidable (joined u x y) := by
  unfold joined
  infer_instance

def links (r : Node → Node → Prop) (x : Node) (xs : List Node) (z : Node) : Prop :=
  match xs with
  | [] => r x z
  | y::ys => r x y ∧ links r y ys z

def test (u : ℕ) (x : Node) (xs : List Node) (z : Node) : Bool :=
  match xs with
  | [] => decide (joined u x z)
  | y::ys => decide (joined u x y) && test u y ys z

theorem test_iff (u : ℕ) (x : Node) (xs : List Node) (z : Node) :
    test u x xs z = true ↔ links (joined u) x xs z := by
  induction xs generalizing x with
  | nil => simp [test,links]
  | cons y ys ih => simp [test,links,ih]

def Track.ok (p : Track) : Prop :=
  0 < p.unit ∧ p.first.s = 0 ∧ p.first.b = p.last.s ∧
    p.last.s + p.last.b = p.unit ∧ p.first.ok p.unit ∧ p.last.ok p.unit ∧
    test p.unit p.first p.middle p.last = true

instance (p : Track) : Decidable p.ok := by
  unfold Track.ok
  infer_instance

noncomputable section
def Node.time (x : Node) (u : ℕ) : ℝ := x.s / (u:ℝ)
def Node.rate (x : Node) (u : ℕ) : ℝ := x.b / (u:ℝ)
def Node.slope (x : Node) (u : ℕ) : ℝ := x.c / (u:ℝ)

def Track.t (p : Track) : ℝ := p.last.rate p.unit
def Track.q (p : Track) : ℝ := p.first.rate p.unit

structure Arc where
  s : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def arc (u : ℕ) (x y : Node) : Arc :=
  ⟨x.time u,x.rate u,x.slope u,y.time u-x.time u,y.slope u⟩

namespace Arc

def time (a : Arc) (z : ℝ) : ℝ := a.s + a.d*z
def rate (a : Arc) (z : ℝ) : ℝ := a.b + a.d*(a.c*z + (a.e-a.c)/2*z*z)
def slope (a : Arc) (z : ℝ) : ℝ := a.c + (a.e-a.c)*z

theorem time_der (a : Arc) (z : ℝ) : HasDerivAt a.time a.d z := by
  unfold time
  simpa using ((hasDerivAt_id' z).const_mul a.d).const_add a.s

theorem rate_der (a : Arc) (z : ℝ) : HasDerivAt a.rate (a.d * a.slope z) z := by
  have h := hasDerivAt_id' z
  have e := (((h.const_mul a.c).fun_add ((h.const_mul ((a.e-a.c)/2)).fun_mul h)).const_mul a.d).const_add a.b
  convert e using 1
  · rfl
  · unfold slope
    ring

theorem slope_range (a : Arc) (hc : 0 ≤ a.c ∧ a.c ≤ 2) (he : 0 ≤ a.e ∧ a.e ≤ 2)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : a.slope z ∈ Icc (0:ℝ) 2 := by
  unfold slope
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) hc.1, mul_nonneg hz.1 he.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hc.2),
      mul_nonneg hz.1 (sub_nonneg.mpr he.2)]

theorem mono (a : Arc) (hd : 0 ≤ a.d) (hc : 0 ≤ a.c) (he : 0 ≤ a.e)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    a.rate x ≤ a.rate y := by
  unfold rate
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hd
  have p := mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg
    (mul_nonneg hc (show 0 ≤ 2 - x - y by linarith [hx.2,hy.2]))
    (mul_nonneg he (add_nonneg hx.1 hy.1)))
  linarith

end Arc

variable {u : ℕ} {x y : Node}

theorem Node.bounds (hu : 0 < u) (hx : x.ok u) :
    x.time u ∈ Icc (0:ℝ) (3/5) ∧ x.rate u ∈ Icc (2/5:ℝ) (3/5) ∧
      (0 ≤ x.slope u ∧ x.slope u ≤ 2) := by
  have h : (0:ℝ) < u := by exact_mod_cast hu
  obtain ⟨t,b,c,_,e⟩ := hx
  have ta : 5*(x.s:ℝ) ≤ 3*u := by exact_mod_cast t
  have tb : 2*(u:ℝ) ≤ 5*x.b := by exact_mod_cast b
  have tc : 5*(x.b:ℝ) ≤ 3*u := by exact_mod_cast c
  have te : (x.c:ℝ) < 2*u := by exact_mod_cast e
  unfold time rate slope
  exact ⟨⟨by positivity, (div_le_iff₀ h).2 (by linarith)⟩,
    ⟨(le_div_iff₀ h).2 (by linarith), (div_le_iff₀ h).2 (by linarith)⟩,
    by positivity, (div_le_iff₀ h).2 te.le⟩

theorem joined.end_eq (hu : 0 < u) (h : joined u x y) :
    (arc u x y).time 1 = y.time u ∧ (arc u x y).rate 1 = y.rate u ∧
    (arc u x y).slope 1 = y.slope u := by
  have eq : 2*(u:ℝ)*y.b + x.s*((x.c:ℝ)+y.c) =
      2*(u:ℝ)*x.b + y.s*((x.c:ℝ)+y.c) := by exact_mod_cast h.2.2.2.2
  have h0 : (0:ℝ)<u := by exact_mod_cast hu
  unfold arc Arc.time Arc.rate Arc.slope Node.rate Node.slope Node.time
  dsimp
  refine ⟨by ring, ?_, by ring⟩
  field_simp
  linarith

theorem joined.length_pos (hu : 0 < u) (h : joined u x y) : 0 < (arc u x y).d := by
  have h0 : (0:ℝ)<u := by exact_mod_cast hu
  exact sub_pos.mpr ((div_lt_div_iff_of_pos_right h0).2 (by exact_mod_cast h.2.2.1))

theorem joined.range (hu : 0 < u) (h : joined u x y) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    let a := arc u x y
    a.time z ∈ Icc (0:ℝ) (3/5) ∧ a.rate z ∈ Icc (2/5:ℝ) (3/5) ∧
    a.slope z ∈ Icc (0:ℝ) 2 := by
  obtain ⟨hx,hb,hc⟩ := Node.bounds hu h.1
  obtain ⟨hy,hh,he⟩ := Node.bounds hu h.2.1
  have hd := (h.length_pos hu).le
  have e := h.end_eq hu
  let a := arc u x y
  have ht : a.time 0 = x.time u := by simp [a,arc,Arc.time]
  have hr : a.rate 0 = x.rate u := by simp [a,arc,Arc.rate]
  have mt : Monotone a.time := fun v w hvw =>
    add_le_add_right (mul_le_mul_of_nonneg_left hvw hd) _
  have mr : MonotoneOn a.rate (Icc (0:ℝ) 1) := fun _ hv _ hw hh' => a.mono hd hc.1 he.1 hv hw hh'
  exact ⟨⟨hx.1.trans (ht.ge.trans (mt hz.1)), (mt hz.2).trans (e.1.le.trans hy.2)⟩,
    ⟨hb.1.trans (hr.ge.trans (mr (left_mem_Icc.mpr zero_le_one) hz hz.1)),
      (mr hz (right_mem_Icc.mpr zero_le_one) hz.2).trans (e.2.1.le.trans hh.2)⟩,
    a.slope_range hc he hz⟩

theorem Track.complement {p : Track} (h : p.ok) : p.q + p.t = 1 := by
  have hu : (0:ℝ)<p.unit := by exact_mod_cast h.1
  unfold q t Node.rate
  rw [h.2.2.1,← add_div,← Nat.cast_add,h.2.2.2.1, div_self hu.ne']

end
end V4
