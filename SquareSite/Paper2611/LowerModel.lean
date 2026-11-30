module

public import SquareSite.TransportModel

/-! Definitions for the finite lower-bound certificate of the preprint
"Two-sided bounds for site percolation on the square lattice" (hexagon 2611.01212v1),
Section 2. The comparison density is `q = 11171/20000` and the column sites of the
two-layer graph are open with probability `p = 1 - q`.

Parent states follow `SquareSite.Comparison.Local.Parent`: for a parent of type `+`,
`weak` is the state 01 (lower site only), `strong` is 10 (upper site only) and `both` is 11.
The paper calls 10 and 11 "strong"; both use the discard probability `d`. Masks list
successful slots: majority slots are `0, …, m-1`, and the minority slot is `m`. -/

@[expose] public section

namespace SquareSite.Paper2611

open SquareSite.Comparison.Local

/-- Comparison density `q`, discard probability `d`, retention `γ` and the
constants `T, Z, M, N` of Lemma 2.3. -/
def q₀ : ℚ := 11171/20000
def d₀ : ℚ := 337/5000
def γ₀ : ℚ := 1459/2500
def T₀ : ℚ := 33/100
def Z₀ : ℚ := 243/625
def M₀ : ℚ := 41009/100000
def N₀ : ℚ := 2367/5000

/-- `F(v,w) = (p+qv)/(p+qv+qw)` with `p = 1-q`. -/
def F (q v w : ℚ) : ℚ := ((1-q) + q*v) / ((1-q) + q*v + q*w)

/-- `B = 1/q`, `B* = q/(q²+d(1-q²))`, `K = 1/(1-2d)`, `a_h = 1/(1+hq)`. -/
def B (q : ℚ) : ℚ := 1/q
def Bstar (q d : ℚ) : ℚ := q/(q^2 + d*(1-q^2))
def K (d : ℚ) : ℚ := 1/(1-2*d)
def a (q h : ℚ) : ℚ := 1/(1+h*q)
/-- Lower bound for a minority side branch with retention `h`. -/
def D (q h T : ℚ) : ℚ := min (a q h) (F q T (h * B q))

/-- The scalar inequalities used in the proof of Lemma 2.3. -/
def scalarCertificate (q d γ T Z M N : ℚ) : Prop :=
  (∀ h ∈ ({1, γ} : Finset ℚ),
    1 ≤ Bstar q d ∧ Bstar q d ≤ B q ∧ 1 ≤ 1/(1-h*(1-q)) ∧ 1/(1-h*(1-q)) ≤ B q ∧
    a q 1 ≤ a q h ∧ T ≤ a q 1) ∧
  T ≤ F q (T^2) (B q) ∧ N ≤ F q (T^2) 1 ∧ Z ≤ N ∧
  -- middle column of the table (all steps)
  Z ≤ F q (D q γ T * Z) (Bstar q d) ∧ Z ≤ F q (D q 1 T * Z) (K d) ∧
  Z ≤ F q (D q 1 T * γ * Z) 1 ∧
  -- last column of the table (final step to b)
  M ≤ F q (a q γ * Z) (Bstar q d) ∧ M ≤ F q (a q 1 * Z) (K d) ∧
  M ≤ F q (a q 1 * γ * Z) 1

instance (q d γ T Z M N : ℚ) : Decidable (scalarCertificate q d γ T Z M N) := by
  unfold scalarCertificate
  infer_instance

/-- Probability that the majority record of a parent in state `a` is one particular
mask with `j` successes out of `m` actual majority slots. -/
def majorityMass (q d : ℚ) (m j : ℕ) (pa : Parent) : ℚ :=
  let u := natural q pa
  let ds := if pa = .weak then 0 else d
  if m < 2 then u^j * (1-u)^(m-j) else
    match j with
    | 0 => (1-u)^2
    | 1 => u*(1-u) + ds*u^2
    | _ => (1 - 2*ds)*u^2

/-- `h = γ` when there are two majority slots and exactly one published majority success. -/
def retentionOf (γ : ℚ) (m j : ℕ) : ℚ := if m = 2 ∧ j = 1 then γ else 1

/-- Probability of a published minority success: `p` for state 10 and `p + hpq` otherwise. -/
def minoritySuccess (q h : ℚ) : Parent → ℚ
  | .strong => 1-q
  | _ => (1-q)*(1+h*q)

/-- Probability of a published mask given the hidden parent state. -/
def publishedMass (q d γ : ℚ) (s : Shape) (y : Mask) (pa : Parent) : ℚ :=
  let j := successes s y
  let h := retentionOf γ s.majority j
  let base := majorityMass q d s.majority j pa
  if s.minority then
    (if s.majority ∈ y then base * minoritySuccess q h pa else base * (1 - minoritySuccess q h pa))
  else base

/-- Lower end of the input interval from Lemma 2.3. -/
def inputLow (γ M N : ℚ) (m : ℕ) : ℚ := if m = 2 then M else min M (γ*N)

/-- Unnormalised published mass at posterior weights `q, qv, p` on states 01, 10, 11. -/
def recordBase (q d γ : ℚ) (s : Shape) (y : Mask) : ℚ :=
  q * publishedMass q d γ s y .weak + (1-q) * publishedMass q d γ s y .both

def recordSlope (q d γ : ℚ) (s : Shape) (y : Mask) : ℚ :=
  q * publishedMass q d γ s y .strong

/-- Mixture probability of an upward-closed event minus its Bernoulli(q) probability,
multiplied by the normaliser `1 + qv`. -/
def margin (q d γ v : ℚ) (s : Shape) (U : Finset Mask) : ℚ :=
  ∑ y ∈ U, (recordBase q d γ s y + v * recordSlope q d γ s y - (1+q*v) * independentMass q s y)

/-- The finite comparisons of Section 2.3: normalisation of the published law, all
upward-closed events at both endpoints of the input interval, and the root inequality. -/
def lowerCertificate (q d γ M N : ℚ) : Prop :=
  q < 1 - q^2 ∧ 0 ≤ d ∧ 2*d < 1 ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ ∀ s ∈ shapes,
    (∀ pa ∈ ({.weak, .strong, .both} : Finset Parent),
      (∑ y ∈ s.masks, publishedMass q d γ s y pa) = 1 ∧ ∀ y ∈ s.masks, 0 ≤ publishedMass q d γ s y pa) ∧
    ∀ U ∈ s.upperEvents, 0 < margin q d γ (inputLow γ M N s.majority) s U ∧ 0 < margin q d γ 1 s U

instance (q d γ M N : ℚ) : Decidable (lowerCertificate q d γ M N) := by
  unfold lowerCertificate
  infer_instance

/-- Observed mask probability at a real posterior input `v`. -/
noncomputable def observedMass (s : Shape) (v : ℝ) (y : Mask) : ℝ :=
  ((recordBase q₀ d₀ γ₀ s y : ℝ) + v * (recordSlope q₀ d₀ γ₀ s y : ℝ)) / (1 + (q₀ : ℝ)*v)

/-- The event "at least one of the two majority children succeeds" for shape (2,0). -/
def eitherMajority : Finset Mask := {{0}, {1}, {0,1}}

/-- Real form of `F(v,w) = (p+qv)/(p+qv+qw)`. -/
noncomputable def Fr (q v w : ℝ) : ℝ := ((1-q) + q*v) / ((1-q) + q*v + q*w)

end SquareSite.Paper2611
