module

public import SquareSite.Lower.TwoStepLowerCert
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! ### Real-valued lifting of the 1-step and 1153-state 2-step lower-bound certificates -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Lower.TwoStep

def q0 : ℝ := (q0Q : ℝ)
def p0 : ℝ := (p0Q : ℝ)
def w0 : ℝ := (w0Q : ℝ)
def v0 : ℝ := (v0Q : ℝ)
def z0 : ℝ := (z0Q : ℝ)

theorem q0_eq : q0 = 2821 / 5000 := by unfold q0 q0Q; push_cast; rfl
theorem p0_eq : p0 = 2179 / 5000 := by unfold p0 p0Q; push_cast; rfl
theorem qp_sum : q0 + p0 = 1 := by rw [q0_eq, p0_eq]; norm_num

theorem typeLaw_nonneg_real (typ : SlotType) (m : Mark) : 0 ≤ (typeLaw typ m : ℝ) := by
  exact_mod_cast typeLaw_nonneg typ m

theorem typeLaw_sum_real (typ : SlotType) : ∑ m : Mark, (typeLaw typ m : ℝ) = 1 := by
  have h := congrArg (Rat.castHom ℝ) (typeLaw_sum typ)
  simpa [map_sum] using h

/-! #### 1-step single-site domination -/

theorem single_dom_of_mem {z : ℚ} {typ : SlotType}
    (hp : (z, typ) ∈ ([(1, SlotType.F), (1 - w0Q, .F), (1 - v0Q, .F), (1, .L), (z0Q, .L)] : List (ℚ × SlotType)))
    (h g : Mark0 → ℝ)
    (hmono : ∀ r out : Mark0, Mark0.le out r = true → h out ≤ g r) :
    ∑ out : Mark0, (targetLaw typ out : ℝ) * h out ≤
      ∑ r : Mark0, (muMix z r : ℝ) * g r := by
  obtain ⟨hnn, hrow, hle, hmarg⟩ := singleKernel_valid (z, typ) hp
  have hmu_nn : ∀ r : Mark0, 0 ≤ (muMix z r : ℝ) := by
    have hz0 : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1 := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        norm_num [w0Q, v0Q, z0Q]
    intro r
    unfold muMix
    have hm1 : 0 ≤ (muMinus r : ℝ) := by cases r <;> norm_num [muMinus, q0Q, p0Q]
    have hm2 : 0 ≤ (muPlus r : ℝ) := by cases r <;> norm_num [muPlus, q0Q, p0Q]
    push_cast
    nlinarith
  calc
    ∑ out : Mark0, (targetLaw typ out : ℝ) * h out
        = ∑ out : Mark0, (∑ r : Mark0, (muMix z r : ℝ) * (singleKernel z typ r out : ℝ)) * h out := by
          refine Finset.sum_congr rfl fun out _ ↦ ?_
          have hm : (targetLaw typ out : ℝ) = ∑ r : Mark0, (muMix z r : ℝ) * (singleKernel z typ r out : ℝ) := by
            have := congrArg (Rat.castHom ℝ) (hmarg out).symm
            simpa [map_sum, map_mul] using this
          rw [hm]
    _ = ∑ r : Mark0, (muMix z r : ℝ) * ∑ out : Mark0, (singleKernel z typ r out : ℝ) * h out := by
          simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ ≤ ∑ r : Mark0, (muMix z r : ℝ) * ∑ out : Mark0, (singleKernel z typ r out : ℝ) * g r := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hmu_nn r)
          refine Finset.sum_le_sum fun out _ ↦ ?_
          by_cases hk : singleKernel z typ r out = 0
          · simp [hk]
          · exact mul_le_mul_of_nonneg_left (hmono r out (hle r out hk)) (by exact_mod_cast hnn r out)
    _ = ∑ r : Mark0, (muMix z r : ℝ) * g r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_mul]
          have hr : (∑ out : Mark0, (singleKernel z typ r out : ℝ)) = 1 := by
            have := congrArg (Rat.castHom ℝ) (hrow r)
            simpa [map_sum] using this
          rw [hr, one_mul]

/-! #### `NatTree` lemmas for telescoping the 1153-state 2-step flow -/

private def NatTree.Wf : ℕ → NatTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.Wf d ∧ r.Wf d
  | _, _ => False

private theorem NatTree.wf_zero (d : ℕ) : (NatTree.zero d).Wf d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private theorem NatTree.getAt_zero (d idx : ℕ) : (NatTree.zero d).getAt d idx = 0 := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    simp only [NatTree.zero, NatTree.getAt]
    split_ifs <;> exact ih _

private theorem NatTree.wf_addAt {d idx val : ℕ} {t : NatTree} (ht : t.Wf d) :
    (t.addAt d idx val).Wf d := by
  induction d generalizing idx t with
  | zero => cases t <;> simp [NatTree.Wf, NatTree.addAt] at ht ⊢
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      simp only [NatTree.addAt]
      split_ifs
      · exact ⟨ih hl, hr⟩
      · exact ⟨hl, ih hr⟩

private theorem NatTree.getAt_addAt {d idx val j : ℕ} {t : NatTree} (ht : t.Wf d)
    (hidx : idx < 2 ^ d) (hj : j < 2 ^ d) :
    (t.addAt d idx val).getAt d j = t.getAt d j + if j = idx then val else 0 := by
  induction d generalizing idx j t with
  | zero =>
    cases t with
    | leaf v =>
      have : idx = 0 := by omega
      have : j = 0 := by omega
      subst_vars; simp [NatTree.addAt, NatTree.getAt]
    | node _ _ => exact False.elim ht
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      have hidx' : idx / 2 < 2 ^ d := by omega
      have hj' : j / 2 < 2 ^ d := by omega
      by_cases hi : idx % 2 = 0 <;> by_cases hjm : j % 2 = 0
      · simp only [NatTree.addAt, NatTree.getAt, hi, hjm, ↓reduceIte]
        rw [ih hl hidx' hj']
        have : (j / 2 = idx / 2) ↔ (j = idx) := by omega
        simp [this]
      · have hne : j ≠ idx := by omega
        simp [NatTree.addAt, NatTree.getAt, hi, hjm, hne]
      · have hne : j ≠ idx := by omega
        simp [NatTree.addAt, NatTree.getAt, hi, hjm, hne]
      · simp only [NatTree.addAt, NatTree.getAt, hi, hjm, ↓reduceIte]
        rw [ih hr hidx' hj']
        have : (j / 2 = idx / 2) ↔ (j = idx) := by omega
        simp [this]

private theorem checkAllRange_true {lo len : ℕ} {f : ℕ → Bool}
    (h : checkAllRange lo len f = true) :
    ∀ s, lo ≤ s → s < lo + len → f s = true := by
  induction len using Nat.strong_induction_on generalizing lo with
  | ind len ih =>
    match len with
    | 0 => intro s h1 h2; omega
    | 1 =>
      intro s h1 h2
      have : s = lo := by omega
      subst this; simpa [checkAllRange] using h
    | n + 2 =>
      simp only [checkAllRange, Bool.and_eq_true] at h
      intro s h1 h2
      by_cases hlt : s < lo + (n + 2) / 2
      · exact ih ((n + 2) / 2) (by omega) h.1 s h1 hlt
      · exact ih (n + 2 - (n + 2) / 2) (by omega) h.2 s (by omega) (by omega)

private theorem foldl_tree_getAt (L : List (ℕ × ℕ × ℕ)) (proj : ℕ × ℕ × ℕ → ℕ)
    (t : NatTree) (ht : t.Wf 11)
    (hL : ∀ e ∈ L, proj e < 2 ^ 11) (j : ℕ) (hj : j < 2 ^ 11) :
    (L.foldl (fun t' e ↦ t'.addAt 11 (proj e) e.2.2) t).getAt 11 j =
      t.getAt 11 j + (L.map (fun e ↦ if j = proj e then e.2.2 else 0)).sum := by
  induction L generalizing t with
  | nil => simp
  | cons e rest ih =>
    have he : proj e < 2 ^ 11 := hL e (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, proj x < 2 ^ 11 := fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (t.addAt 11 (proj e) e.2.2) (NatTree.wf_addAt ht) hrest,
      NatTree.getAt_addAt ht he hj]
    omega

private theorem foldl_chunks_eq (chunks : List (List (ℕ × ℕ × ℕ)))
    (f : NatTree → (ℕ × ℕ × ℕ) → NatTree) (t : NatTree) :
    chunks.foldl (fun t' ch ↦ ch.foldl f t') t = chunks.flatten.foldl f t := by
  induction chunks generalizing t with
  | nil => rfl
  | cons ch rest ih =>
    simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
    exact ih (ch.foldl f t)

private theorem nat_cast_list_sum_ite (L : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ → Prop) [DecidablePred p] :
    ((L.map (fun e ↦ if p e then e.2.2 else 0)).sum : ℝ) =
      (L.map (fun e ↦ if p e then (e.2.2 : ℝ) else 0)).sum := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    split_ifs <;> simp

private theorem sum_range_ite_mul (n a : ℕ) (ha : a < n) (c : ℝ) (h : ℕ → ℝ) :
    ∑ s ∈ Finset.range n, (if s = a then c else 0) * h s = c * h a := by
  have h1 : ∀ s ∈ Finset.range n, (if s = a then c else 0) * h s = if s = a then c * h a else 0 := by
    intro s _
    by_cases hsa : s = a
    · subst hsa; simp
    · simp [hsa]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range n) a (fun _ ↦ c * h a)]
  simp [Finset.mem_range.mpr ha]

/-- Main telescoping inequality on the 1153-state DAG: for any `h : ℕ → ℝ` that is antitone
along every valid flow edge, `∑ tgtNat s * h s ≤ ∑ supNat s * h s`. -/
theorem twoStepLower_dom_nat (h : ℕ → ℝ)
    (hanti : ∀ u v : ℕ, u < 1153 → v < 1153 → isValidEdge u v = true → h v ≤ h u) :
    ∑ s ∈ Finset.range 1153, (tgtNat s : ℝ) * h s ≤
      ∑ s ∈ Finset.range 1153, (supNat s : ℝ) * h s := by
  have hfv := flow_valid
  simp only [checkFlow, Bool.and_eq_true] at hfv
  obtain ⟨hok, hbal⟩ := hfv
  have hok_all : ∀ e ∈ flowEdges, e.1 < 1153 ∧ e.2.1 < 1153 ∧ isValidEdge e.1 e.2.1 = true := by
    intro e he
    rw [flowEdges, List.mem_flatten] at he
    obtain ⟨ch, hch, hech⟩ := he
    have h1 := List.all_eq_true.mp hok ch hch
    have h2 := List.all_eq_true.mp h1 e hech
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩
  have hbal_s : ∀ s < 1153, supNat s + inTree.getAt 11 s = tgtNat s + outTree.getAt 11 s := by
    intro s hs
    have := checkAllRange_true hbal s (Nat.zero_le s) (by omega)
    simpa [beq_iff_eq] using this
  have hin_eq : ∀ s < 1153,
      inTree.getAt 11 s = (flowEdges.map (fun e ↦ if s = e.2.1 then e.2.2 else 0)).sum := by
    intro s hs
    rw [inTree, foldl_chunks_eq, ← flowEdges]
    rw [foldl_tree_getAt flowEdges (fun e ↦ e.2.1) (NatTree.zero 11) (NatTree.wf_zero 11)
      (fun e he ↦ by have := (hok_all e he).2.1; omega) s (by omega)]
    rw [NatTree.getAt_zero, zero_add]
  have hout_eq : ∀ s < 1153,
      outTree.getAt 11 s = (flowEdges.map (fun e ↦ if s = e.1 then e.2.2 else 0)).sum := by
    intro s hs
    rw [outTree, foldl_chunks_eq, ← flowEdges]
    rw [foldl_tree_getAt flowEdges (fun e ↦ e.1) (NatTree.zero 11) (NatTree.wf_zero 11)
      (fun e he ↦ by have := (hok_all e he).1; omega) s (by omega)]
    rw [NatTree.getAt_zero, zero_add]
  suffices hdiff : 0 ≤ ∑ s ∈ Finset.range 1153, ((supNat s : ℝ) - (tgtNat s : ℝ)) * h s by
    have hsplit :
        ∑ s ∈ Finset.range 1153, ((supNat s : ℝ) - (tgtNat s : ℝ)) * h s =
          (∑ s ∈ Finset.range 1153, (supNat s : ℝ) * h s) -
          (∑ s ∈ Finset.range 1153, (tgtNat s : ℝ) * h s) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hterm : ∀ s ∈ Finset.range 1153,
      ((supNat s : ℝ) - (tgtNat s : ℝ)) * h s =
        ((flowEdges.map (fun e ↦ if s = e.1 then (e.2.2 : ℝ) else 0)).sum -
         (flowEdges.map (fun e ↦ if s = e.2.1 then (e.2.2 : ℝ) else 0)).sum) * h s := by
    intro s hs
    have hs' : s < 1153 := Finset.mem_range.mp hs
    have hb : (supNat s : ℝ) + (inTree.getAt 11 s : ℝ) = (tgtNat s : ℝ) + (outTree.getAt 11 s : ℝ) := by
      exact_mod_cast hbal_s s hs'
    have hi : (inTree.getAt 11 s : ℝ) = (flowEdges.map (fun e ↦ if s = e.2.1 then (e.2.2 : ℝ) else 0)).sum := by
      rw [hin_eq s hs']; exact nat_cast_list_sum_ite flowEdges (fun e ↦ s = e.2.1)
    have ho : (outTree.getAt 11 s : ℝ) = (flowEdges.map (fun e ↦ if s = e.1 then (e.2.2 : ℝ) else 0)).sum := by
      rw [hout_eq s hs']; exact nat_cast_list_sum_ite flowEdges (fun e ↦ s = e.1)
    congr 1; linarith
  rw [Finset.sum_congr rfl hterm]
  have hswap : ∀ (N : ℕ) (L : List (ℕ × ℕ × ℕ)),
      (∀ e ∈ L, e.1 < N ∧ e.2.1 < N) →
      ∑ s ∈ Finset.range N,
        ((L.map (fun e ↦ if s = e.1 then (e.2.2 : ℝ) else 0)).sum -
         (L.map (fun e ↦ if s = e.2.1 then (e.2.2 : ℝ) else 0)).sum) * h s =
      (L.map (fun e ↦ (e.2.2 : ℝ) * (h e.1 - h e.2.1))).sum := by
    intro N L
    induction L with
    | nil => intro _; simp
    | cons e rest ih =>
      intro hL
      have he := hL e (List.mem_cons_self ..)
      have hrest := fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons]
      have hsp : ∀ s ∈ Finset.range N,
          (((if s = e.1 then (e.2.2 : ℝ) else 0) + (rest.map (fun x ↦ if s = x.1 then (x.2.2 : ℝ) else 0)).sum) -
           ((if s = e.2.1 then (e.2.2 : ℝ) else 0) + (rest.map (fun x ↦ if s = x.2.1 then (x.2.2 : ℝ) else 0)).sum)) * h s =
          ((if s = e.1 then (e.2.2 : ℝ) else 0) * h s - (if s = e.2.1 then (e.2.2 : ℝ) else 0) * h s) +
          ((rest.map (fun x ↦ if s = x.1 then (x.2.2 : ℝ) else 0)).sum -
           (rest.map (fun x ↦ if s = x.2.1 then (x.2.2 : ℝ) else 0)).sum) * h s := by
        intro s _; ring
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, ih hrest]
      refine congrArg (· + _) ?_
      rw [Finset.sum_sub_distrib, sum_range_ite_mul N e.1 he.1 _ h,
        sum_range_ite_mul N e.2.1 he.2 _ h]
      ring
  have hsw := hswap 1153 flowEdges (fun e he ↦ ⟨(hok_all e he).1, (hok_all e he).2.1⟩)
  have hnn : 0 ≤ (flowEdges.map (fun e ↦ (e.2.2 : ℝ) * (h e.1 - h e.2.1))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨h1, h2, hval⟩ := hok_all e he
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hanti e.1 e.2.1 h1 h2 hval))
  linarith

end SquareSite.Lower.TwoStep

/-! #### Clean real-valued unpacking of `twoStepLower_dom_nat` -/

namespace SquareSite.Lower.TwoStep

def mark0OfNat : ℕ → Mark0
  | 1 => .W
  | 2 => .S
  | 3 => .C
  | _ => .zero

theorem mark0OfNat_toNat (m : Mark0) : mark0OfNat m.toNat = m := by
  cases m <;> rfl

theorem toNat_mark0OfNat {n : ℕ} (hn : n < 4) : (mark0OfNat n).toNat = n := by
  interval_cases n <;> rfl

theorem mark0_sum_eq_range4 (f : Mark0 → ℝ) :
    ∑ m : Mark0, f m = ∑ i ∈ Finset.range 4, f (mark0OfNat i) := by
  have h1 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h1]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, mark0OfNat]
  ring

theorem sum_range_split (a b : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (a + b), f s =
      (∑ s ∈ Finset.range a, f s) + (∑ i ∈ Finset.range b, f (a + i)) := by
  rw [Finset.sum_range_add]

theorem sum_range_mul_four (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n * 4), f i =
      ∑ q ∈ Finset.range n, ∑ r ∈ Finset.range 4, f (q * 4 + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ (f := fun q ↦ ∑ r ∈ Finset.range 4, f (q * 4 + r))]

theorem sum_range64_eq (f : Mark0 → Mark0 → Mark0 → ℝ) :
    ∑ i ∈ Finset.range 64, f (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)) =
      ∑ a : Mark0, ∑ b : Mark0, ∑ c : Mark0, f a b c := by
  have h64 : (64 : ℕ) = 16 * 4 := rfl
  rw [h64, sum_range_mul_four 16]
  have h16 : (16 : ℕ) = 4 * 4 := rfl
  rw [h16, sum_range_mul_four 4]
  simp_rw [mark0_sum_eq_range4]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext b; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  have ha4 : a < 4 := Finset.mem_range.mp ha
  have hb4 : b < 4 := Finset.mem_range.mp hb
  have hc4 : c < 4 := Finset.mem_range.mp hc
  have h1 : ((c * 4 + b) * 4 + a) % 4 = a := by omega
  have h2 : (((c * 4 + b) * 4 + a) / 4) % 4 = b := by omega
  have h3 : (((c * 4 + b) * 4 + a) / (4 * 4)) % 4 = c := by omega
  rw [h1, h2, h3]

theorem sum_range1024_eq (f : Mark0 → Mark0 → Mark0 → Mark0 → Mark0 → ℝ) :
    ∑ i ∈ Finset.range 1024,
        f (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4))
          (mark0OfNat ((i / 64) % 4)) (mark0OfNat ((i / 256) % 4)) =
      ∑ a : Mark0, ∑ b : Mark0, ∑ c : Mark0, ∑ d : Mark0, ∑ e : Mark0, f a b c d e := by
  have h1024 : (1024 : ℕ) = 256 * 4 := rfl
  rw [h1024, sum_range_mul_four 256]
  have h256 : (256 : ℕ) = 64 * 4 := rfl
  rw [h256, sum_range_mul_four 64]
  have h64 : (64 : ℕ) = 16 * 4 := rfl
  rw [h64, sum_range_mul_four 16]
  have h16 : (16 : ℕ) = 4 * 4 := rfl
  rw [h16, sum_range_mul_four 4]
  simp_rw [mark0_sum_eq_range4]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext b; rw [Finset.sum_comm]
    arg 2; ext c; rw [Finset.sum_comm]
    arg 2; ext d; rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext c; rw [Finset.sum_comm]
    arg 2; ext d; rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext d; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun d hd ↦
    Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  have he4 := Finset.mem_range.mp he; have hd4 := Finset.mem_range.mp hd
  have hc4 := Finset.mem_range.mp hc; have hb4 := Finset.mem_range.mp hb
  have ha4 := Finset.mem_range.mp ha
  have h1 : ((((e * 4 + d) * 4 + c) * 4 + b) * 4 + a) % 4 = a := by omega
  have h2 : (((((e * 4 + d) * 4 + c) * 4 + b) * 4 + a) / 4) % 4 = b := by omega
  have h3 : (((((e * 4 + d) * 4 + c) * 4 + b) * 4 + a) / (4 * 4)) % 4 = c := by omega
  have h4 : (((((e * 4 + d) * 4 + c) * 4 + b) * 4 + a) / (4 * 4 * 4)) % 4 = d := by omega
  have h5 : (((((e * 4 + d) * 4 + c) * 4 + b) * 4 + a) / (4 * 4 * 4 * 4)) % 4 = e := by omega
  rw [h1, h2, h3, h4, h5]

private theorem mpN_cast (m : Mark0) : (mpN m.toNat : ℝ) / 25000000 = (muPlus m : ℝ) := by
  cases m <;> norm_num [mpN, Mark0.toNat, muPlus, q0Q, p0Q]

private theorem mmN_cast (m : Mark0) : (mmN m.toNat : ℝ) / 25000000 = (muMinus m : ℝ) := by
  cases m <;> norm_num [mmN, Mark0.toNat, muMinus, q0Q, p0Q]

private theorem tFN_cast (m : Mark0) : (tFN m.toNat : ℝ) / 100000000 = (targetLaw .F m : ℝ) := by
  cases m <;> norm_num [tFN, Mark0.toNat, targetLaw, typeLaw, q0Q, p0Q, w0Q, z0Q]

private theorem tLN_cast (m : Mark0) : (tLN m.toNat : ℝ) / 100000000 = (targetLaw .L m : ℝ) := by
  cases m <;> norm_num [tLN, Mark0.toNat, targetLaw, typeLaw, q0Q, p0Q, v0Q, z0Q]

private theorem muInN_cast (y1 y2 : Mark0) :
    (muInN y1.toNat y2.toNat : ℝ) / (500 * 25000000 ^ 2) =
      w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ) := by
  cases y1 <;> cases y2 <;> norm_num [muInN, mpN, mmN, Mark0.toNat, w0, w0Q, muMinus, muPlus, q0Q, p0Q]

private theorem isHasseStep_mark0 {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : isHasseStep a b = true) :
    Mark0.le (mark0OfNat b) (mark0OfNat a) = true := by
  interval_cases a <;> interval_cases b <;> simp [isHasseStep, mark0OfNat, Mark0.le] at h ⊢

private theorem isHasseK_3_le {a b : ℕ} (_ha : a < 64) (_hb : b < 64) (h : isHasseK 3 a b = true) :
    Mark0.le (mark0OfNat (b % 4)) (mark0OfNat (a % 4)) = true ∧
    Mark0.le (mark0OfNat ((b / 4) % 4)) (mark0OfNat ((a / 4) % 4)) = true ∧
    Mark0.le (mark0OfNat ((b / 16) % 4)) (mark0OfNat ((a / 16) % 4)) = true := by
  have refl_m : ∀ m : Mark0, Mark0.le m m = true := fun m ↦ by cases m <;> rfl
  simp only [isHasseK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.div_div_eq_div_mul] at h
  rcases h with ⟨h0, hq0⟩ | ⟨he0, ⟨h1, hq1⟩ | ⟨he1, ⟨h2, _⟩ | ⟨_, hbot⟩⟩⟩
  · refine ⟨isHasseStep_mark0 (by omega) (by omega) h0, ?_, ?_⟩
    · have : b / 4 = a / 4 := hq0.symm; rw [this]; exact refl_m _
    · have : b / 16 = a / 16 := by omega
      rw [this]; exact refl_m _
  · refine ⟨?_, isHasseStep_mark0 (by omega) (by omega) h1, ?_⟩
    · rw [he0]; exact refl_m _
    · have : b / 16 = a / 16 := by omega
      rw [this]; exact refl_m _
  · refine ⟨?_, ?_, isHasseStep_mark0 (by omega) (by omega) h2⟩
    · rw [he0]; exact refl_m _
    · rw [he1]; exact refl_m _
  · simp at hbot

private theorem isHasseK_5_le {a b : ℕ} (ha : a < 1024) (hb : b < 1024) (h : isHasseK 5 a b = true) :
    Mark0.le (mark0OfNat (b % 4)) (mark0OfNat (a % 4)) = true ∧
    Mark0.le (mark0OfNat ((b / 4) % 4)) (mark0OfNat ((a / 4) % 4)) = true ∧
    Mark0.le (mark0OfNat ((b / 16) % 4)) (mark0OfNat ((a / 16) % 4)) = true ∧
    Mark0.le (mark0OfNat ((b / 64) % 4)) (mark0OfNat ((a / 64) % 4)) = true ∧
    Mark0.le (mark0OfNat ((b / 256) % 4)) (mark0OfNat ((a / 256) % 4)) = true := by
  have refl_m : ∀ m : Mark0, Mark0.le m m = true := fun m ↦ by cases m <;> rfl
  simp only [isHasseK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.div_div_eq_div_mul] at h
  rcases h with ⟨h0, hq0⟩ | ⟨he0, ⟨h1, hq1⟩ | ⟨he1, ⟨h2, hq2⟩ | ⟨he2, ⟨h3, hq3⟩ | ⟨he3, ⟨h4, _⟩ | ⟨_, hbot⟩⟩⟩⟩⟩
  · refine ⟨isHasseStep_mark0 (by omega) (by omega) h0, ?_, ?_, ?_, ?_⟩
    · have : b / 4 = a / 4 := hq0.symm; rw [this]; exact refl_m _
    · have : b / 16 = a / 16 := by omega
      rw [this]; exact refl_m _
    · have : b / 64 = a / 64 := by omega
      rw [this]; exact refl_m _
    · have : b / 256 = a / 256 := by omega
      rw [this]; exact refl_m _
  · refine ⟨?_, isHasseStep_mark0 (by omega) (by omega) h1, ?_, ?_, ?_⟩
    · rw [he0]; exact refl_m _
    · have : b / 16 = a / 16 := by omega
      rw [this]; exact refl_m _
    · have : b / 64 = a / 64 := by omega
      rw [this]; exact refl_m _
    · have : b / 256 = a / 256 := by omega
      rw [this]; exact refl_m _
  · refine ⟨?_, ?_, isHasseStep_mark0 (by omega) (by omega) h2, ?_, ?_⟩
    · rw [he0]; exact refl_m _
    · rw [he1]; exact refl_m _
    · have : b / 64 = a / 64 := by omega
      rw [this]; exact refl_m _
    · have : b / 256 = a / 256 := by omega
      rw [this]; exact refl_m _
  · refine ⟨?_, ?_, ?_, isHasseStep_mark0 (by omega) (by omega) h3, ?_⟩
    · rw [he0]; exact refl_m _
    · rw [he1]; exact refl_m _
    · rw [he2]; exact refl_m _
    · have : b / 256 = a / 256 := by omega
      rw [this]; exact refl_m _
  · refine ⟨?_, ?_, ?_, ?_, isHasseStep_mark0 (by omega) (by omega) h4⟩
    · rw [he0]; exact refl_m _
    · rw [he1]; exact refl_m _
    · rw [he2]; exact refl_m _
    · rw [he3]; exact refl_m _
  · simp at hbot

def muMaj (y d : Mark0) : ℝ :=
  match y with | .S | .C => (muPlus d : ℝ) | _ => (muMinus d : ℝ)

def muMin (y d : Mark0) : ℝ :=
  match y with | .W | .C => (muPlus d : ℝ) | _ => (muMinus d : ℝ)

def muU (y1 y2 d : Mark0) : ℝ :=
  match y1, y2 with
  | .S, _ | .C, _ | _, .S | _, .C => (muPlus d : ℝ)
  | _, _ => (muMinus d : ℝ)

private theorem colMaj_cast (y d : Mark0) : (colMaj y.toNat d.toNat : ℝ) / 25000000 = muMaj y d := by
  cases y <;> cases d <;> norm_num [colMaj, Mark0.toNat, muMaj, mpN, mmN, muPlus, muMinus, q0Q, p0Q]

private theorem colMin_cast (y d : Mark0) : (colMin y.toNat d.toNat : ℝ) / 25000000 = muMin y d := by
  cases y <;> cases d <;> norm_num [colMin, Mark0.toNat, muMin, mpN, mmN, muPlus, muMinus, q0Q, p0Q]

private theorem colU_cast (y1 y2 d : Mark0) : (colU y1.toNat y2.toNat d.toNat : ℝ) / 25000000 = muU y1 y2 d := by
  cases y1 <;> cases y2 <;> cases d <;> norm_num [colU, Mark0.toNat, muU, mpN, mmN, muPlus, muMinus, q0Q, p0Q]

private theorem foldl_range4_sum (f : ℕ → ℕ → ℕ) :
    ((List.range 4).foldl (fun acc y1 ↦ (List.range 4).foldl (fun acc2 y2 ↦ acc2 + f y1 y2) acc) 0 : ℕ) =
      ∑ y1 : Mark0, ∑ y2 : Mark0, f y1.toNat y2.toNat := by
  have h4 : List.range 4 = [0, 1, 2, 3] := by decide
  rw [h4]
  have hu : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [hu]
  simp [List.foldl, Mark0.toNat]
  omega

/-- High-level real-valued 2-step domination theorem for expanding an `F`-site with 2 fresh
majority children `(y1, y2)` into the 5-site 2-step boundary `(v1, m1, u, m2, v2)`. -/
theorem twoStepLower_dom_real
    (h0 : ℝ)
    (hL : Mark0 → Mark0 → Mark0 → ℝ)
    (hR : Mark0 → Mark0 → Mark0 → ℝ)
    (hB : Mark0 → Mark0 → Mark0 → Mark0 → Mark0 → ℝ)
    (G : Mark0 → Mark0 → ℝ)
    (G_S00 : ℝ)
    (hG_S00_0 : h0 ≤ G_S00)
    (hG_S00_L : ∑ u : Mark0, (muMinus u : ℝ) * hL .zero .zero u ≤ G_S00)
    (hG_S00_R : ∑ u : Mark0, (muMinus u : ℝ) * hR u .zero .zero ≤ G_S00)
    (hL_mono : ∀ v1 m1 u v1' m1' u',
      Mark0.le v1' v1 = true → Mark0.le m1' m1 = true → Mark0.le u' u = true →
      hL v1' m1' u' ≤ hL v1 m1 u)
    (hR_mono : ∀ u m2 v2 u' m2' v2',
      Mark0.le u' u = true → Mark0.le m2' m2 = true → Mark0.le v2' v2 = true →
      hR u' m2' v2' ≤ hR u m2 v2)
    (hB_mono : ∀ v1 m1 u m2 v2 v1' m1' u' m2' v2',
      Mark0.le v1' v1 = true → Mark0.le m1' m1 = true → Mark0.le u' u = true →
      Mark0.le m2' m2 = true → Mark0.le v2' v2 = true →
      hB v1' m1' u' m2' v2' ≤ hB v1 m1 u m2 v2)
    (h0_L : hL .zero .zero .zero ≤ h0)
    (h0_R : hR .zero .zero .zero ≤ h0)
    (h0_B : hB .zero .zero .zero .zero .zero ≤ h0)
    (hL_B : ∀ v1 m1 u, hB v1 m1 u .zero .zero ≤ hL v1 m1 u)
    (hR_B : ∀ u m2 v2, hB .zero .zero u m2 v2 ≤ hR u m2 v2)
    (hG0 : h0 ≤ G .zero .zero)
    (hGL : ∀ y1 y2 : Mark0, splitLN y1.toNat y2.toNat ≠ 0 →
      ∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0,
        muMaj y1 v1 * muMin y1 m1 * muMaj y1 u * hL v1 m1 u ≤ G y1 y2)
    (hGR : ∀ y1 y2 : Mark0, splitRN y1.toNat y2.toNat ≠ 0 →
      ∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
        muMaj y2 u * muMin y2 m2 * muMaj y2 v2 * hR u m2 v2 ≤ G y1 y2)
    (hGB : ∀ y1 y2 : Mark0, splitBN y1.toNat y2.toNat ≠ 0 →
      ∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
        muMaj y1 v1 * muMin y1 m1 * muU y1 y2 u * muMin y2 m2 * muMaj y2 v2 * hB v1 m1 u m2 v2 ≤ G y1 y2) :
    p0 ^ 2 * h0 +
      (q0 * p0) * (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0,
        (targetLaw .F v1 : ℝ) * (targetLaw .L m1 : ℝ) * (targetLaw .F u : ℝ) * hL v1 m1 u) +
      (p0 * q0) * (∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
        (targetLaw .F u : ℝ) * (targetLaw .L m2 : ℝ) * (targetLaw .F v2 : ℝ) * hR u m2 v2) +
      q0 ^ 2 * (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
        (targetLaw .F v1 : ℝ) * (targetLaw .L m1 : ℝ) * (targetLaw .F u : ℝ) *
        (targetLaw .L m2 : ℝ) * (targetLaw .F v2 : ℝ) * hB v1 m1 u m2 v2) ≤
      w0 * (∑ y1 : Mark0, ∑ y2 : Mark0, (muMinus y1 : ℝ) * (muMinus y2 : ℝ) * G y1 y2) +
      (1 - w0) * (∑ y1 : Mark0, ∑ y2 : Mark0, (muPlus y1 : ℝ) * (muPlus y2 : ℝ) *
        (if y1 = .zero ∧ y2 = .zero then G_S00 else G y1 y2)) := by
  let h : ℕ → ℝ := fun s ↦
    if s = 0 then h0
    else if s < 65 then
      let idx := s - 1
      hL (mark0OfNat (idx % 4)) (mark0OfNat ((idx / 4) % 4)) (mark0OfNat ((idx / 16) % 4))
    else if s < 129 then
      let idx := s - 65
      hR (mark0OfNat (idx % 4)) (mark0OfNat ((idx / 4) % 4)) (mark0OfNat ((idx / 16) % 4))
    else
      let idx := s - 129
      hB (mark0OfNat (idx % 4)) (mark0OfNat ((idx / 4) % 4)) (mark0OfNat ((idx / 16) % 4))
         (mark0OfNat ((idx / 64) % 4)) (mark0OfNat ((idx / 256) % 4))
  have hanti : ∀ u v : ℕ, u < 1153 → v < 1153 → isValidEdge u v = true → h v ≤ h u := by
    intro u v hu hv hedge
    unfold isValidEdge at hedge
    by_cases hu0 : u = 0
    · subst hu0
      simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hedge
      rcases hedge with (rfl | rfl) | rfl
      · simpa [h, mark0OfNat] using h0_L
      · simpa [h, mark0OfNat] using h0_R
      · simpa [h, mark0OfNat] using h0_B
    · by_cases hu65 : u < 65
      · simp only [hu0, ↓reduceIte, hu65] at hedge
        split_ifs at hedge with hvL hvB
        · obtain ⟨h1, h2, h3⟩ := isHasseK_3_le (by omega) (by omega) hedge
          have hv0 : v ≠ 0 := by omega
          simp only [h, hu0, hv0, hu65, hvL.1, ↓reduceIte]
          exact hL_mono _ _ _ _ _ _ h1 h2 h3
        · simp only [beq_iff_eq] at hedge
          have hv0 : v ≠ 0 := by omega
          have hv65 : ¬ v < 65 := by omega
          have hv129 : ¬ v < 129 := by omega
          simp only [h, hu0, hv0, hu65, hv65, hv129, ↓reduceIte]
          have hsub : v - 129 = u - 1 := by omega
          rw [hsub]
          have h64_0 : (u - 1) / 64 = 0 := by omega
          have h256_0 : (u - 1) / 256 = 0 := by omega
          simp only [h64_0, h256_0, Nat.zero_mod, mark0OfNat]
          exact hL_B _ _ _
      · by_cases hu129 : u < 129
        · simp only [hu0, hu65, hu129, ↓reduceIte] at hedge
          split_ifs at hedge with hvR hvB
          · obtain ⟨h1, h2, h3⟩ := isHasseK_3_le (by omega) (by omega) hedge
            have hv0 : v ≠ 0 := by omega
            have hv65 : ¬ v < 65 := by omega
            simp only [h, hu0, hv0, hu65, hv65, hu129, hvR.2, ↓reduceIte]
            exact hR_mono _ _ _ _ _ _ h1 h2 h3
          · simp only [beq_iff_eq] at hedge
            have hv0 : v ≠ 0 := by omega
            have hv65 : ¬ v < 65 := by omega
            have hv129 : ¬ v < 129 := by omega
            simp only [h, hu0, hv0, hu65, hv65, hu129, hv129, ↓reduceIte]
            have hsub : v - 129 = (u - 65) * 16 := by omega
            rw [hsub]
            have h1 : ((u - 65) * 16) % 4 = 0 := by omega
            have h2 : (((u - 65) * 16) / 4) % 4 = 0 := by omega
            have h3 : (((u - 65) * 16) / 16) % 4 = (u - 65) % 4 := by omega
            have h4 : (((u - 65) * 16) / 64) % 4 = ((u - 65) / 4) % 4 := by omega
            have h5 : (((u - 65) * 16) / 256) % 4 = ((u - 65) / 16) % 4 := by omega
            simp only [h1, h2, h3, h4, h5, mark0OfNat]
            exact hR_B _ _ _
        · simp only [hu0, hu65, hu129, hu, ↓reduceIte] at hedge
          split_ifs at hedge with hvB
          · obtain ⟨h1, h2, h3, h4, h5⟩ := isHasseK_5_le (by omega) (by omega) hedge
            have hv0 : v ≠ 0 := by omega
            have hv65 : ¬ v < 65 := by omega
            have hv129 : ¬ v < 129 := by omega
            simp only [h, hu0, hv0, hu65, hv65, hu129, hv129, ↓reduceIte]
            exact hB_mono _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  have hdom := twoStepLower_dom_nat h hanti
  have hDpos : (0 : ℝ) < (certD : ℝ) := by unfold certD; norm_num
  have hdiv :
      (∑ s ∈ Finset.range 1153, (tgtNat s : ℝ) * h s) / (certD : ℝ) ≤
      (∑ s ∈ Finset.range 1153, (supNat s : ℝ) * h s) / (certD : ℝ) :=
    div_le_div_of_nonneg_right hdom hDpos.le
  have hsplit_sum : ∀ (f : ℕ → ℝ),
      ∑ s ∈ Finset.range 1153, f s =
        f 0 + (∑ i ∈ Finset.range 64, f (1 + i)) +
              (∑ i ∈ Finset.range 64, f (65 + i)) +
              (∑ i ∈ Finset.range 1024, f (129 + i)) := by
    intro f
    have h1153 : (1153 : ℕ) = 129 + 1024 := rfl
    have h129 : (129 : ℕ) = 65 + 64 := rfl
    have h65 : (65 : ℕ) = 1 + 64 := rfl
    rw [h1153, sum_range_split 129 1024, h129, sum_range_split 65 64, h65, sum_range_split 1 64]
    simp
  have hLHS :
      (∑ s ∈ Finset.range 1153, (tgtNat s : ℝ) * h s) / (certD : ℝ) =
        p0 ^ 2 * h0 +
        (q0 * p0) * (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0,
          (targetLaw .F v1 : ℝ) * (targetLaw .L m1 : ℝ) * (targetLaw .F u : ℝ) * hL v1 m1 u) +
        (p0 * q0) * (∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
          (targetLaw .F u : ℝ) * (targetLaw .L m2 : ℝ) * (targetLaw .F v2 : ℝ) * hR u m2 v2) +
        q0 ^ 2 * (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
          (targetLaw .F v1 : ℝ) * (targetLaw .L m1 : ℝ) * (targetLaw .F u : ℝ) *
          (targetLaw .L m2 : ℝ) * (targetLaw .F v2 : ℝ) * hB v1 m1 u m2 v2) := by
    rw [hsplit_sum]
    simp only [add_div]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · simp only [tgtNat, h, ↓reduceIte, certD, p0_eq]; norm_num; ring
    · rw [Finset.sum_div]
      have hterm : ∀ i ∈ Finset.range 64,
          (tgtNat (1 + i) : ℝ) * h (1 + i) / (certD : ℝ) =
            (q0 * p0) * ((targetLaw .F (mark0OfNat (i % 4)) : ℝ) *
              (targetLaw .L (mark0OfNat ((i / 4) % 4)) : ℝ) *
              (targetLaw .F (mark0OfNat ((i / 16) % 4)) : ℝ) *
              hL (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4))) := by
        intro i hi; have hi64 := Finset.mem_range.mp hi
        have h1 : 1 + i ≠ 0 := by omega
        have h2 : 1 + i < 65 := by omega
        simp only [tgtNat, h, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [← tFN_cast, ← tLN_cast, ← tFN_cast,
          toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega),
          q0_eq, p0_eq]
        unfold certD; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range64_eq (fun v1 m1 u => (targetLaw .F v1 : ℝ) * (targetLaw .L m1 : ℝ) * (targetLaw .F u : ℝ) * hL v1 m1 u)]
    · rw [Finset.sum_div]
      have hterm : ∀ i ∈ Finset.range 64,
          (tgtNat (65 + i) : ℝ) * h (65 + i) / (certD : ℝ) =
            (p0 * q0) * ((targetLaw .F (mark0OfNat (i % 4)) : ℝ) *
              (targetLaw .L (mark0OfNat ((i / 4) % 4)) : ℝ) *
              (targetLaw .F (mark0OfNat ((i / 16) % 4)) : ℝ) *
              hR (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4))) := by
        intro i hi; have hi64 := Finset.mem_range.mp hi
        have h1 : 65 + i ≠ 0 := by omega
        have h2 : ¬ 65 + i < 65 := by omega
        have h3 : 65 + i < 129 := by omega
        simp only [tgtNat, h, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [← tFN_cast, ← tLN_cast, ← tFN_cast,
          toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega),
          q0_eq, p0_eq]
        unfold certD; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range64_eq (fun u m2 v2 => (targetLaw .F u : ℝ) * (targetLaw .L m2 : ℝ) * (targetLaw .F v2 : ℝ) * hR u m2 v2)]
    · rw [Finset.sum_div]
      have hterm : ∀ i ∈ Finset.range 1024,
          (tgtNat (129 + i) : ℝ) * h (129 + i) / (certD : ℝ) =
            q0 ^ 2 * ((targetLaw .F (mark0OfNat (i % 4)) : ℝ) *
              (targetLaw .L (mark0OfNat ((i / 4) % 4)) : ℝ) *
              (targetLaw .F (mark0OfNat ((i / 16) % 4)) : ℝ) *
              (targetLaw .L (mark0OfNat ((i / 64) % 4)) : ℝ) *
              (targetLaw .F (mark0OfNat ((i / 256) % 4)) : ℝ) *
              hB (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4))
                 (mark0OfNat ((i / 64) % 4)) (mark0OfNat ((i / 256) % 4))) := by
        intro i hi; have hi1024 := Finset.mem_range.mp hi
        have h1 : 129 + i ≠ 0 := by omega
        have h2 : ¬ 129 + i < 65 := by omega
        have h3 : ¬ 129 + i < 129 := by omega
        simp only [tgtNat, h, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [← tFN_cast, ← tLN_cast, ← tFN_cast, ← tLN_cast, ← tFN_cast,
          toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega),
          toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega), q0_eq]
        unfold certD; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range1024_eq (fun v1 m1 u m2 v2 => (targetLaw .F v1 : ℝ) * (targetLaw .L m1 : ℝ) * (targetLaw .F u : ℝ) * (targetLaw .L m2 : ℝ) * (targetLaw .F v2 : ℝ) * hB v1 m1 u m2 v2)]
  have hRHS :
      (∑ s ∈ Finset.range 1153, (supNat s : ℝ) * h s) / (certD : ℝ) ≤
        w0 * (∑ y1 : Mark0, ∑ y2 : Mark0, (muMinus y1 : ℝ) * (muMinus y2 : ℝ) * G y1 y2) +
        (1 - w0) * (∑ y1 : Mark0, ∑ y2 : Mark0, (muPlus y1 : ℝ) * (muPlus y2 : ℝ) *
          (if y1 = .zero ∧ y2 = .zero then G_S00 else G y1 y2)) := by
    rw [hsplit_sum]
    simp only [add_div]
    have hP0 :
        (supNat 0 : ℝ) * h 0 / (certD : ℝ) =
          w0 * (muMinus .zero : ℝ) * (muMinus .zero : ℝ) * h0 +
          (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((48 : ℝ) / 50) * h0 := by
      simp only [supNat, h, ↓reduceIte, certD, w0, w0Q, muMinus, muPlus, mmN, mpN, q0Q]
      push_cast; ring
    have hPL :
        (∑ i ∈ Finset.range 64, (supNat (1 + i) : ℝ) * h (1 + i)) / (certD : ℝ) =
          (∑ y1 : Mark0, ∑ y2 : Mark0,
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
              ((splitLN y1.toNat y2.toNat : ℝ) / 50) *
              (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0,
                muMaj y1 v1 * muMin y1 m1 * muMaj y1 u * hL v1 m1 u)) +
          (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
            (∑ u : Mark0, (muMinus u : ℝ) * hL .zero .zero u) := by
      rw [Finset.sum_div]
      have hterm : ∀ i ∈ Finset.range 64,
          (supNat (1 + i) : ℝ) * h (1 + i) / (certD : ℝ) =
            (∑ y1 : Mark0, ∑ y2 : Mark0,
              (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
                ((splitLN y1.toNat y2.toNat : ℝ) / 50) *
                (muMaj y1 (mark0OfNat (i % 4)) * muMin y1 (mark0OfNat ((i / 4) % 4)) *
                 muMaj y1 (mark0OfNat ((i / 16) % 4)) *
                 hL (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))) +
            (if i % 4 = 0 ∧ (i / 4) % 4 = 0 then
              (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
                ((muMinus (mark0OfNat ((i / 16) % 4)) : ℝ) *
                  hL (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))
            else 0) := by
        intro i hi; have hi64 := Finset.mem_range.mp hi
        have h1 : 1 + i ≠ 0 := by omega
        have h2 : 1 + i < 65 := by omega
        simp only [supNat, h, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
        have hf := foldl_range4_sum (fun y1 y2 ↦
          if splitLN y1 y2 = 0 then 0 else muInN y1 y2 * splitLN y1 y2 * colMaj y1 (i % 4) * colMin y1 ((i / 4) % 4) * colMaj y1 ((i / 16) % 4))
        have hfold_eq : (List.range 4).foldl (fun acc y1 ↦ (List.range 4).foldl (fun acc2 y2 ↦
            if splitLN y1 y2 = 0 then acc2 else acc2 + muInN y1 y2 * splitLN y1 y2 * colMaj y1 (i % 4) * colMin y1 ((i / 4) % 4) * colMaj y1 ((i / 16) % 4)) acc) 0 =
            (List.range 4).foldl (fun acc y1 ↦ (List.range 4).foldl (fun acc2 y2 ↦
            acc2 + (if splitLN y1 y2 = 0 then 0 else muInN y1 y2 * splitLN y1 y2 * colMaj y1 (i % 4) * colMin y1 ((i / 4) % 4) * colMaj y1 ((i / 16) % 4))) acc) 0 := by
          congr 1; funext acc y1; congr 1; funext acc2 y2; split_ifs <;> omega
        rw [hfold_eq, hf]
        push_cast
        rw [mul_add, add_mul, add_div]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun y1 _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun y2 _ ↦ ?_
          rw [← muInN_cast y1 y2, ← colMaj_cast, ← colMin_cast, ← colMaj_cast,
            toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega)]
          by_cases hsp : splitLN y1.toNat y2.toNat = 0
          · simp [hsp]
          · simp only [hsp, ↓reduceIte, certD]; push_cast; ring
        · by_cases hvm : i % 4 = 0 ∧ (i / 4) % 4 = 0
          · simp only [hvm, and_self, ↓reduceIte]
            rw [← mmN_cast (mark0OfNat ((i / 16) % 4)), toNat_mark0OfNat (by omega)]
            simp only [certD, w0, w0Q, muPlus, mpN, q0Q]; push_cast; ring
          · simp [hvm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1 _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y2 _ ↦ ?_
        rw [← Finset.mul_sum, sum_range64_eq (fun v1 m1 u => muMaj y1 v1 * muMin y1 m1 * muMaj y1 u * hL v1 m1 u)]
      · have hsum_u :
            ∑ i ∈ Finset.range 64,
              (if i % 4 = 0 ∧ (i / 4) % 4 = 0 then
                (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
                  ((muMinus (mark0OfNat ((i / 16) % 4)) : ℝ) *
                    hL (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))
              else 0) =
            ∑ i ∈ Finset.range 64,
              (if mark0OfNat (i % 4) = .zero ∧ mark0OfNat ((i / 4) % 4) = .zero then
                (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
                  ((muMinus (mark0OfNat ((i / 16) % 4)) : ℝ) *
                    hL (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))
              else 0) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi64 := Finset.mem_range.mp hi
          have hiff : (i % 4 = 0 ∧ (i / 4) % 4 = 0) ↔ (mark0OfNat (i % 4) = .zero ∧ mark0OfNat ((i / 4) % 4) = .zero) := by
            have h1 : i % 4 < 4 := by omega
            have h2 : (i / 4) % 4 < 4 := by omega
            constructor
            · rintro ⟨a, b⟩; simp [a, b, mark0OfNat]
            · rintro ⟨a, b⟩
              have ha := congrArg Mark0.toNat a; rw [toNat_mark0OfNat h1] at ha
              have hb := congrArg Mark0.toNat b; rw [toNat_mark0OfNat h2] at hb
              exact ⟨ha, hb⟩
          simp [hiff]
        rw [hsum_u, sum_range64_eq (fun v1 m1 u =>
          if v1 = .zero ∧ m1 = .zero then
            (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) * ((muMinus u : ℝ) * hL v1 m1 u)
          else 0)]
        rw [Finset.sum_eq_single .zero]
        · rw [Finset.sum_eq_single .zero]
          · simp only [and_self, ↓reduceIte, Finset.mul_sum]
          · intro m1 _ hm1; refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [hm1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v1 _ hv1; refine Finset.sum_eq_zero fun m1 _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_; simp [hv1]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hPR :
        (∑ i ∈ Finset.range 64, (supNat (65 + i) : ℝ) * h (65 + i)) / (certD : ℝ) =
          (∑ y1 : Mark0, ∑ y2 : Mark0,
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
              ((splitRN y1.toNat y2.toNat : ℝ) / 50) *
              (∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
                muMaj y2 u * muMin y2 m2 * muMaj y2 v2 * hR u m2 v2)) +
          (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
            (∑ u : Mark0, (muMinus u : ℝ) * hR u .zero .zero) := by
      rw [Finset.sum_div]
      have hterm : ∀ i ∈ Finset.range 64,
          (supNat (65 + i) : ℝ) * h (65 + i) / (certD : ℝ) =
            (∑ y1 : Mark0, ∑ y2 : Mark0,
              (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
                ((splitRN y1.toNat y2.toNat : ℝ) / 50) *
                (muMaj y2 (mark0OfNat (i % 4)) * muMin y2 (mark0OfNat ((i / 4) % 4)) *
                 muMaj y2 (mark0OfNat ((i / 16) % 4)) *
                 hR (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))) +
            (if (i / 4) % 4 = 0 ∧ (i / 16) % 4 = 0 then
              (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
                ((muMinus (mark0OfNat (i % 4)) : ℝ) *
                  hR (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))
            else 0) := by
        intro i hi; have hi64 := Finset.mem_range.mp hi
        have h1 : 65 + i ≠ 0 := by omega
        have h2 : ¬ 65 + i < 65 := by omega
        have h3 : 65 + i < 129 := by omega
        simp only [supNat, h, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
        have hf := foldl_range4_sum (fun y1 y2 ↦
          if splitRN y1 y2 = 0 then 0 else muInN y1 y2 * splitRN y1 y2 * colMaj y2 (i % 4) * colMin y2 ((i / 4) % 4) * colMaj y2 ((i / 16) % 4))
        have hfold_eq : (List.range 4).foldl (fun acc y1 ↦ (List.range 4).foldl (fun acc2 y2 ↦
            if splitRN y1 y2 = 0 then acc2 else acc2 + muInN y1 y2 * splitRN y1 y2 * colMaj y2 (i % 4) * colMin y2 ((i / 4) % 4) * colMaj y2 ((i / 16) % 4)) acc) 0 =
            (List.range 4).foldl (fun acc y1 ↦ (List.range 4).foldl (fun acc2 y2 ↦
            acc2 + (if splitRN y1 y2 = 0 then 0 else muInN y1 y2 * splitRN y1 y2 * colMaj y2 (i % 4) * colMin y2 ((i / 4) % 4) * colMaj y2 ((i / 16) % 4))) acc) 0 := by
          congr 1; funext acc y1; congr 1; funext acc2 y2; split_ifs <;> omega
        rw [hfold_eq, hf]
        push_cast
        rw [mul_add, add_mul, add_div]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun y1 _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun y2 _ ↦ ?_
          rw [← muInN_cast y1 y2, ← colMaj_cast, ← colMin_cast, ← colMaj_cast,
            toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega)]
          by_cases hsp : splitRN y1.toNat y2.toNat = 0
          · simp [hsp]
          · simp only [hsp, ↓reduceIte, certD]; push_cast; ring
        · by_cases hmv : (i / 4) % 4 = 0 ∧ (i / 16) % 4 = 0
          · simp only [hmv, and_self, ↓reduceIte]
            rw [← mmN_cast (mark0OfNat (i % 4)), toNat_mark0OfNat (by omega)]
            simp only [certD, w0, w0Q, muPlus, mpN, q0Q]; push_cast; ring
          · simp [hmv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1 _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y2 _ ↦ ?_
        rw [← Finset.mul_sum, sum_range64_eq (fun u m2 v2 => muMaj y2 u * muMin y2 m2 * muMaj y2 v2 * hR u m2 v2)]
      · have hsum_u :
            ∑ i ∈ Finset.range 64,
              (if (i / 4) % 4 = 0 ∧ (i / 16) % 4 = 0 then
                (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
                  ((muMinus (mark0OfNat (i % 4)) : ℝ) *
                    hR (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))
              else 0) =
            ∑ i ∈ Finset.range 64,
              (if mark0OfNat ((i / 4) % 4) = .zero ∧ mark0OfNat ((i / 16) % 4) = .zero then
                (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
                  ((muMinus (mark0OfNat (i % 4)) : ℝ) *
                    hR (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4)))
              else 0) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi64 := Finset.mem_range.mp hi
          have hiff : ((i / 4) % 4 = 0 ∧ (i / 16) % 4 = 0) ↔ (mark0OfNat ((i / 4) % 4) = .zero ∧ mark0OfNat ((i / 16) % 4) = .zero) := by
            have h1 : (i / 4) % 4 < 4 := by omega
            have h2 : (i / 16) % 4 < 4 := by omega
            constructor
            · rintro ⟨a, b⟩; simp [a, b, mark0OfNat]
            · rintro ⟨a, b⟩
              have ha := congrArg Mark0.toNat a; rw [toNat_mark0OfNat h1] at ha
              have hb := congrArg Mark0.toNat b; rw [toNat_mark0OfNat h2] at hb
              exact ⟨ha, hb⟩
          simp [hiff]
        rw [hsum_u, sum_range64_eq (fun u m2 v2 =>
          if m2 = .zero ∧ v2 = .zero then
            (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) * ((muMinus u : ℝ) * hR u m2 v2)
          else 0)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_eq_single .zero]
        · rw [Finset.sum_eq_single .zero]
          · simp
          · intro v2 _ hv2; simp [hv2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m2 _ hm2; refine Finset.sum_eq_zero fun v2 _ ↦ ?_; simp [hm2]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hPB :
        (∑ i ∈ Finset.range 1024, (supNat (129 + i) : ℝ) * h (129 + i)) / (certD : ℝ) =
          ∑ y1 : Mark0, ∑ y2 : Mark0,
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
              ((splitBN y1.toNat y2.toNat : ℝ) / 50) *
              (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
                muMaj y1 v1 * muMin y1 m1 * muU y1 y2 u * muMin y2 m2 * muMaj y2 v2 * hB v1 m1 u m2 v2) := by
      rw [Finset.sum_div]
      have hterm : ∀ i ∈ Finset.range 1024,
          (supNat (129 + i) : ℝ) * h (129 + i) / (certD : ℝ) =
            ∑ y1 : Mark0, ∑ y2 : Mark0,
              (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
                ((splitBN y1.toNat y2.toNat : ℝ) / 50) *
                (muMaj y1 (mark0OfNat (i % 4)) * muMin y1 (mark0OfNat ((i / 4) % 4)) *
                 muU y1 y2 (mark0OfNat ((i / 16) % 4)) * muMin y2 (mark0OfNat ((i / 64) % 4)) *
                 muMaj y2 (mark0OfNat ((i / 256) % 4)) *
                 hB (mark0OfNat (i % 4)) (mark0OfNat ((i / 4) % 4)) (mark0OfNat ((i / 16) % 4))
                    (mark0OfNat ((i / 64) % 4)) (mark0OfNat ((i / 256) % 4))) := by
        intro i hi; have hi1024 := Finset.mem_range.mp hi
        have h1 : 129 + i ≠ 0 := by omega
        have h2 : ¬ 129 + i < 65 := by omega
        have h3 : ¬ 129 + i < 129 := by omega
        simp only [supNat, h, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
        have hf := foldl_range4_sum (fun y1 y2 ↦
          if splitBN y1 y2 = 0 then 0 else muInN y1 y2 * splitBN y1 y2 * colMaj y1 (i % 4) * colMin y1 ((i / 4) % 4) * colU y1 y2 ((i / 16) % 4) * colMin y2 ((i / 64) % 4) * colMaj y2 ((i / 256) % 4))
        have hfold_eq : (List.range 4).foldl (fun acc y1 ↦ (List.range 4).foldl (fun acc2 y2 ↦
            if splitBN y1 y2 = 0 then acc2 else acc2 + muInN y1 y2 * splitBN y1 y2 * colMaj y1 (i % 4) * colMin y1 ((i / 4) % 4) * colU y1 y2 ((i / 16) % 4) * colMin y2 ((i / 64) % 4) * colMaj y2 ((i / 256) % 4)) acc) 0 =
            (List.range 4).foldl (fun acc y1 ↦ (List.range 4).foldl (fun acc2 y2 ↦
            acc2 + (if splitBN y1 y2 = 0 then 0 else muInN y1 y2 * splitBN y1 y2 * colMaj y1 (i % 4) * colMin y1 ((i / 4) % 4) * colU y1 y2 ((i / 16) % 4) * colMin y2 ((i / 64) % 4) * colMaj y2 ((i / 256) % 4))) acc) 0 := by
          congr 1; funext acc y1; congr 1; funext acc2 y2; split_ifs <;> omega
        rw [hfold_eq, hf]
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun y1 _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun y2 _ ↦ ?_
        rw [← muInN_cast y1 y2, ← colMaj_cast, ← colMin_cast, ← colU_cast, ← colMin_cast, ← colMaj_cast,
          toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega),
          toNat_mark0OfNat (by omega), toNat_mark0OfNat (by omega)]
        by_cases hsp : splitBN y1.toNat y2.toNat = 0
        · simp [hsp]
        · simp only [hsp, ↓reduceIte, certD]; push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ ↦ ?_
      rw [← Finset.mul_sum, sum_range1024_eq (fun v1 m1 u m2 v2 => muMaj y1 v1 * muMin y1 m1 * muU y1 y2 u * muMin y2 m2 * muMaj y2 v2 * hB v1 m1 u m2 v2)]
    rw [hP0, hPL, hPR, hPB]
    have hRHS_comb :
        w0 * (∑ y1 : Mark0, ∑ y2 : Mark0, (muMinus y1 : ℝ) * (muMinus y2 : ℝ) * G y1 y2) +
        (1 - w0) * (∑ y1 : Mark0, ∑ y2 : Mark0, (muPlus y1 : ℝ) * (muPlus y2 : ℝ) *
          (if y1 = .zero ∧ y2 = .zero then G_S00 else G y1 y2)) =
        (w0 * (muMinus .zero : ℝ) * (muMinus .zero : ℝ) * G .zero .zero +
         (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * G_S00) +
        ∑ y1 : Mark0, ∑ y2 : Mark0,
          if y1 = .zero ∧ y2 = .zero then 0 else
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) * G y1 y2 := by
      have h1 : ∀ f : Mark0 → Mark0 → ℝ,
          ∑ y1 : Mark0, ∑ y2 : Mark0, f y1 y2 =
            f .zero .zero + ∑ y1 : Mark0, ∑ y2 : Mark0, if y1 = .zero ∧ y2 = .zero then 0 else f y1 y2 := by
        intro f
        have hF : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
        rw [hF]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
          not_false_eq_true, Finset.sum_singleton, and_self, ↓reduceIte, and_false, false_and]
        ring
      rw [h1 (fun y1 y2 ↦ (muMinus y1 : ℝ) * (muMinus y2 : ℝ) * G y1 y2),
        h1 (fun y1 y2 ↦ (muPlus y1 : ℝ) * (muPlus y2 : ℝ) * (if y1 = .zero ∧ y2 = .zero then G_S00 else G y1 y2))]
      simp only [and_self, ↓reduceIte, mul_add, Finset.mul_sum]
      have hcomb2 :
          (∑ y1 : Mark0, ∑ y2 : Mark0, w0 * (if y1 = .zero ∧ y2 = .zero then 0 else (muMinus y1 : ℝ) * (muMinus y2 : ℝ) * G y1 y2)) +
          (∑ y1 : Mark0, ∑ y2 : Mark0, (1 - w0) * (if y1 = .zero ∧ y2 = .zero then 0 else (muPlus y1 : ℝ) * (muPlus y2 : ℝ) * (if y1 = .zero ∧ y2 = .zero then G_S00 else G y1 y2))) =
          ∑ y1 : Mark0, ∑ y2 : Mark0, if y1 = .zero ∧ y2 = .zero then 0 else
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) * G y1 y2 := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y1 _ ↦ Finset.sum_congr rfl fun y2 _ ↦ ?_
        by_cases h00 : y1 = .zero ∧ y2 = .zero
        · simp [h00]
        · simp [h00]; ring
      linarith
    rw [hRHS_comb]
    have h00_le :
        (w0 * (muMinus .zero : ℝ) * (muMinus .zero : ℝ) * h0 +
         (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((48 : ℝ) / 50) * h0) +
        (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
          (∑ u : Mark0, (muMinus u : ℝ) * hL .zero .zero u) +
        (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * ((1 : ℝ) / 50) *
          (∑ u : Mark0, (muMinus u : ℝ) * hR u .zero .zero) ≤
        w0 * (muMinus .zero : ℝ) * (muMinus .zero : ℝ) * G .zero .zero +
        (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) * G_S00 := by
      have hw_nn : 0 ≤ w0 * (muMinus .zero : ℝ) * (muMinus .zero : ℝ) := by
        norm_num [w0, w0Q, muMinus, q0Q, p0Q]
      have hs_nn : 0 ≤ (1 - w0) * (muPlus .zero : ℝ) * (muPlus .zero : ℝ) := by
        norm_num [w0, w0Q, muPlus, q0Q, p0Q]
      have h1 := mul_le_mul_of_nonneg_left hG0 hw_nn
      have h2 : ((48 : ℝ) / 50) * h0 + ((1 : ℝ) / 50) * (∑ u : Mark0, (muMinus u : ℝ) * hL .zero .zero u) +
          ((1 : ℝ) / 50) * (∑ u : Mark0, (muMinus u : ℝ) * hR u .zero .zero) ≤ G_S00 := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hs_nn
      linarith
    have hrest_le :
        (∑ y1 : Mark0, ∑ y2 : Mark0,
          (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
            ((splitLN y1.toNat y2.toNat : ℝ) / 50) *
            (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0,
              muMaj y1 v1 * muMin y1 m1 * muMaj y1 u * hL v1 m1 u)) +
        (∑ y1 : Mark0, ∑ y2 : Mark0,
          (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
            ((splitRN y1.toNat y2.toNat : ℝ) / 50) *
            (∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
              muMaj y2 u * muMin y2 m2 * muMaj y2 v2 * hR u m2 v2)) +
        (∑ y1 : Mark0, ∑ y2 : Mark0,
          (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
            ((splitBN y1.toNat y2.toNat : ℝ) / 50) *
            (∑ v1 : Mark0, ∑ m1 : Mark0, ∑ u : Mark0, ∑ m2 : Mark0, ∑ v2 : Mark0,
              muMaj y1 v1 * muMin y1 m1 * muU y1 y2 u * muMin y2 m2 * muMaj y2 v2 * hB v1 m1 u m2 v2)) ≤
        ∑ y1 : Mark0, ∑ y2 : Mark0,
          if y1 = .zero ∧ y2 = .zero then 0 else
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) * G y1 y2 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y1 _ ↦ Finset.sum_le_sum fun y2 _ ↦ ?_
      by_cases h00 : y1 = .zero ∧ y2 = .zero
      · rcases h00 with ⟨rfl, rfl⟩
        simp [splitLN, splitRN, splitBN, Mark0.toNat]
      · simp only [h00, ↓reduceIte]
        have hmu_nn : 0 ≤ w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ) := by
          cases y1 <;> cases y2 <;> norm_num [w0, w0Q, muMinus, muPlus, q0Q, p0Q]
        have hsp_sum : (splitLN y1.toNat y2.toNat : ℝ) / 50 +
            (splitRN y1.toNat y2.toNat : ℝ) / 50 + (splitBN y1.toNat y2.toNat : ℝ) / 50 = 1 := by
          cases y1 <;> cases y2 <;> simp at h00 <;> norm_num [splitLN, splitRN, splitBN, Mark0.toNat]
        have hL_le : ((splitLN y1.toNat y2.toNat : ℝ) / 50) *
            (∑ v1, ∑ m1, ∑ u, muMaj y1 v1 * muMin y1 m1 * muMaj y1 u * hL v1 m1 u) ≤
            ((splitLN y1.toNat y2.toNat : ℝ) / 50) * G y1 y2 := by
          by_cases hsp : splitLN y1.toNat y2.toNat = 0
          · simp [hsp]
          · exact mul_le_mul_of_nonneg_left (hGL y1 y2 hsp) (by positivity)
        have hR_le : ((splitRN y1.toNat y2.toNat : ℝ) / 50) *
            (∑ u, ∑ m2, ∑ v2, muMaj y2 u * muMin y2 m2 * muMaj y2 v2 * hR u m2 v2) ≤
            ((splitRN y1.toNat y2.toNat : ℝ) / 50) * G y1 y2 := by
          by_cases hsp : splitRN y1.toNat y2.toNat = 0
          · simp [hsp]
          · exact mul_le_mul_of_nonneg_left (hGR y1 y2 hsp) (by positivity)
        have hB_le : ((splitBN y1.toNat y2.toNat : ℝ) / 50) *
            (∑ v1, ∑ m1, ∑ u, ∑ m2, ∑ v2, muMaj y1 v1 * muMin y1 m1 * muU y1 y2 u * muMin y2 m2 * muMaj y2 v2 * hB v1 m1 u m2 v2) ≤
            ((splitBN y1.toNat y2.toNat : ℝ) / 50) * G y1 y2 := by
          by_cases hsp : splitBN y1.toNat y2.toNat = 0
          · simp [hsp]
          · exact mul_le_mul_of_nonneg_left (hGB y1 y2 hsp) (by positivity)
        have hcomb :
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
              ((splitLN y1.toNat y2.toNat : ℝ) / 50 * (∑ v1, ∑ m1, ∑ u, muMaj y1 v1 * muMin y1 m1 * muMaj y1 u * hL v1 m1 u) +
               (splitRN y1.toNat y2.toNat : ℝ) / 50 * (∑ u, ∑ m2, ∑ v2, muMaj y2 u * muMin y2 m2 * muMaj y2 v2 * hR u m2 v2) +
               (splitBN y1.toNat y2.toNat : ℝ) / 50 * (∑ v1, ∑ m1, ∑ u, ∑ m2, ∑ v2, muMaj y1 v1 * muMin y1 m1 * muU y1 y2 u * muMin y2 m2 * muMaj y2 v2 * hB v1 m1 u m2 v2)) ≤
            (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) * G y1 y2 := by
          calc
            _ ≤ (w0 * (muMinus y1 : ℝ) * (muMinus y2 : ℝ) + (1 - w0) * (muPlus y1 : ℝ) * (muPlus y2 : ℝ)) *
                  (((splitLN y1.toNat y2.toNat : ℝ) / 50 + (splitRN y1.toNat y2.toNat : ℝ) / 50 +
                    (splitBN y1.toNat y2.toNat : ℝ) / 50) * G y1 y2) := by
              apply mul_le_mul_of_nonneg_left _ hmu_nn
              linarith
            _ = _ := by rw [hsp_sum, one_mul]
        linarith
    linarith
  linarith

end SquareSite.Lower.TwoStep
