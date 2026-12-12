import SquareSite.Upper.TorusRusso

/-!
# Generic Kernel-Verified Tile Certificate Engine

Provides 100% kernel-checked (no `native_decide`, no `sorry`) verification primitives for
overlapping-tile differential substitution certificates on any rectangular tile `Lx × Ly`:

1. `BTree Nat`: depth-`d` complete binary tree for `O(d)` flow accumulation and `O(2^d)` balance check.
2. GMP-packed multi-mode lane arithmetic (`lane`, `guardMask`) with no-carry soundness proof,
   verifying all `D + 1` Bernstein modes simultaneously in a single `BTree Nat` pass.
3. Scaled homogeneous Bernstein polynomial arithmetic (`evalHomog`, `polyMul`, `polyAdd`, `polyElev`)
   with zero fractions or rational divisions.
-/

namespace SquareSite.Upper.TileCertEngine

open SquareSite.Upper.TorusRusso

/-! ### Part 1: Complete Binary Tree (`BTree`) for Fast Kernel Accumulation -/

inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
  deriving Repr

def BTree.mkConst {α : Type} (d : Nat) (v : α) : BTree α :=
  match d with
  | 0 => .leaf v
  | d + 1 =>
    let t := BTree.mkConst d v
    .node t t

def BTree.get {α : Type} (d : Nat) (t : BTree α) (i : Nat) : α :=
  match d, t with
  | 0, .leaf v => v
  | d + 1, .node l r =>
    if i &&& 1 == 0 then l.get d (i >>> 1) else r.get d (i >>> 1)
  | _, .leaf v => v
  | 0, .node l _ => l.get 0 0

def BTree.addAt (d : Nat) (t : BTree Nat) (i : Nat) (v : Nat) : BTree Nat :=
  match d, t with
  | 0, .leaf x => .leaf (x + v)
  | d + 1, .node l r =>
    if i &&& 1 == 0 then .node (l.addAt d (i >>> 1) v) r
    else .node l (r.addAt d (i >>> 1) v)
  | _, t => t

def BTree.checkEq (d : Nat) (t1 t2 : BTree Nat) : Bool :=
  match d, t1, t2 with
  | 0, .leaf a, .leaf b => a == b
  | d + 1, .node l1 r1, .node l2 r2 => l1.checkEq d l2 && r1.checkEq d r2
  | _, _, _ => false

/-- Predicate that a `BTree` is a full complete binary tree of exact depth `d`. -/
def BTree.WellFormed {α : Type} : Nat → BTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.WellFormed d ∧ r.WellFormed d
  | _, _ => False

theorem BTree.wellFormed_mkConst {α : Type} (d : Nat) (v : α) :
    (BTree.mkConst d v).WellFormed d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

theorem BTree.wellFormed_addAt {d : Nat} {t : BTree Nat} (ht : t.WellFormed d) (i v : Nat) :
    (t.addAt d i v).WellFormed d := by
  induction d generalizing t i with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact ht
  | succ d ih =>
    cases t with
    | leaf _ => exact ht
    | node l r =>
      unfold BTree.addAt
      split_ifs
      · exact ⟨ih ht.1 _, ht.2⟩
      · exact ⟨ht.1, ih ht.2 _⟩

theorem BTree.get_mkConst {α : Type} (d : Nat) (v : α) (i : Nat) :
    (BTree.mkConst d v).get d i = v := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [BTree.mkConst, BTree.get]
    split_ifs <;> exact ih _

private theorem nat_and_one_eq_mod_two (n : Nat) : (n &&& 1) = n % 2 := by
  rw [Nat.and_one_is_mod]

private theorem nat_shiftRight_one_eq_div_two (n : Nat) : (n >>> 1) = n / 2 := by
  simp [Nat.shiftRight_eq_div_pow]

theorem BTree.get_addAt {d : Nat} {t : BTree Nat} (ht : t.WellFormed d) (i j v : Nat) :
    (t.addAt d i v).get d j =
      if j % 2 ^ d = i % 2 ^ d then t.get d j + v else t.get d j := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf x => simp [BTree.addAt, BTree.get, Nat.mod_one]
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      simp only [BTree.addAt, BTree.get, nat_and_one_eq_mod_two, nat_shiftRight_one_eq_div_two]
      have hmod : ∀ a b : Nat,
          (a % 2 ^ (d + 1) = b % 2 ^ (d + 1)) ↔
          (a % 2 = b % 2 ∧ (a / 2) % 2 ^ d = (b / 2) % 2 ^ d) := by
        intro a b
        have h1 : a % 2 ^ (d + 1) = a % 2 + 2 * ((a / 2) % 2 ^ d) := by
          rw [Nat.pow_succ', Nat.mod_mul]
        have h2 : b % 2 ^ (d + 1) = b % 2 + 2 * ((b / 2) % 2 ^ d) := by
          rw [Nat.pow_succ', Nat.mod_mul]
        rw [h1, h2]
        omega
      by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
      · simp only [hi, hj, beq_self_eq_true, ↓reduceIte, BTree.get, nat_and_one_eq_mod_two,
          nat_shiftRight_one_eq_div_two, ih ht.1]
        by_cases hdiv : j / 2 % 2 ^ d = i / 2 % 2 ^ d
        · have hfull : j % 2 ^ (d + 1) = i % 2 ^ (d + 1) := (hmod j i).2 ⟨by omega, hdiv⟩
          simp [hdiv, hfull]
        · have hfull : j % 2 ^ (d + 1) ≠ i % 2 ^ (d + 1) := fun h ↦ hdiv ((hmod j i).1 h).2
          simp [hdiv, hfull]
      · have hj1 : (j % 2 == 0) = false := beq_false_of_ne hj
        simp only [hi, hj1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, BTree.get,
          nat_and_one_eq_mod_two, nat_shiftRight_one_eq_div_two]
        have hfull : j % 2 ^ (d + 1) ≠ i % 2 ^ (d + 1) := fun h ↦ hj (((hmod j i).1 h).1.trans hi)
        simp [hfull]
      · have hi1 : (i % 2 == 0) = false := beq_false_of_ne hi
        simp only [hi1, hj, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, BTree.get,
          nat_and_one_eq_mod_two, nat_shiftRight_one_eq_div_two]
        have hfull : j % 2 ^ (d + 1) ≠ i % 2 ^ (d + 1) := fun h ↦ hi (((hmod j i).1 h).1.symm.trans hj)
        simp [hfull]
      · have hi1 : (i % 2 == 0) = false := beq_false_of_ne hi
        have hj1 : (j % 2 == 0) = false := beq_false_of_ne hj
        simp only [hi1, hj1, Bool.false_eq_true, ↓reduceIte, BTree.get,
          nat_and_one_eq_mod_two, nat_shiftRight_one_eq_div_two, ih ht.2]
        by_cases hdiv : j / 2 % 2 ^ d = i / 2 % 2 ^ d
        · have hfull : j % 2 ^ (d + 1) = i % 2 ^ (d + 1) := (hmod j i).2 ⟨by omega, hdiv⟩
          simp [hdiv, hfull]
        · have hfull : j % 2 ^ (d + 1) ≠ i % 2 ^ (d + 1) := fun h ↦ hdiv ((hmod j i).1 h).2
          simp [hdiv, hfull]

theorem BTree.get_eq_of_checkEq {d : Nat} {t1 t2 : BTree Nat}
    (h : t1.checkEq d t2 = true) (i : Nat) :
    t1.get d i = t2.get d i := by
  induction d generalizing t1 t2 i with
  | zero =>
    cases t1 <;> cases t2 <;> simp [BTree.checkEq] at h
    simp [BTree.get, h]
  | succ d ih =>
    cases t1 <;> cases t2 <;> simp [BTree.checkEq] at h
    simp only [BTree.get]
    split_ifs
    · exact ih h.1 _
    · exact ih h.2 _

/-! ### Part 2: GMP-Packed Multi-Mode Lane Arithmetic with Guard-Bit Soundness -/

/-- Extract the `m`-th `B`-bit lane of a packed `Nat`. -/
def lane (B m x : Nat) : Nat := (x >>> (B * m)) % (1 <<< B)

/-- Bitmask with `G` guard bits set at positions `[W, W+G)` in each of the `L` lanes of width `W+G`. -/
def guardMask (W G : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => (((1 <<< G) - 1) <<< W) ||| (guardMask W G L <<< (W + G))

theorem testBit_guardMask {W G : Nat} (hpos : 0 < W + G) (L k : Nat) :
    (guardMask W G L).testBit k =
      (decide (k / (W + G) < L) && decide (W ≤ k % (W + G))) := by
  induction L generalizing k with
  | zero => simp [guardMask]
  | succ L ih =>
    simp only [guardMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt : k < W + G
    · have hdiv : k / (W + G) = 0 := Nat.div_eq_of_lt hlt
      have hmod : k % (W + G) = k := Nat.mod_eq_of_lt hlt
      have hge : ¬ (W + G ≤ k) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.or_false, hdiv, Nat.zero_lt_succ,
        decide_true, Bool.true_and, hmod]
      by_cases hW : W ≤ k
      · have hsub : k - W < G := by omega
        have hpow : (1 <<< G) - 1 = 2 ^ G - 1 := by simp [Nat.shiftLeft_eq]
        rw [hpow, Nat.testBit_two_pow_sub_one]
        simp [hW, hsub]
      · simp [hW]
    · have hge : W + G ≤ k := by omega
      have hnot_low : (decide (W ≤ k) && ((1 <<< G) - 1).testBit (k - W)) = false := by
        have hpow : (1 <<< G) - 1 = 2 ^ G - 1 := by simp [Nat.shiftLeft_eq]
        rw [hpow, Nat.testBit_two_pow_sub_one]
        have : ¬ (k - W < G) := by omega
        simp [this]
      rw [hnot_low, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (k - (W + G))]
      have hdiv : (k - (W + G)) / (W + G) + 1 = k / (W + G) := by
        rw [Nat.div_eq_sub_div hpos hge]
      have hmod : (k - (W + G)) % (W + G) = k % (W + G) := by
        rw [Nat.mod_eq_sub_mod hge]
      rw [hmod]
      congr 1
      simp only [decide_eq_decide]
      omega

/-- If `x < 2^((W+G)*L)` and `x &&& guardMask W G L = 0`, then every lane `m < L` is `< 2^W`. -/
theorem lane_lt_of_guardMask {W G L x : Nat}
    (hguard : x &&& guardMask W G L = 0) {m : Nat} (hm : m < L) :
    lane (W + G) m x < 2 ^ W := by
  unfold lane
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
  set v := x / 2 ^ ((W + G) * m) % 2 ^ (W + G)
  have hmod_eq : v % 2 ^ W = v := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hjW : j < W
    · simp [hjW]
    · simp only [hjW, decide_false, Bool.false_and]
      symm
      rw [show v = x / 2 ^ ((W + G) * m) % 2 ^ (W + G) from rfl, Nat.testBit_mod_two_pow]
      by_cases hjlt : j < W + G
      · simp only [hjlt, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
        have hpos : 0 < W + G := by omega
        have hbit0 : (x &&& guardMask W G L).testBit ((W + G) * m + j) = false := by
          rw [hguard]; simp
        rw [Nat.testBit_and, testBit_guardMask hpos] at hbit0
        have hdiv : ((W + G) * m + j) / (W + G) = m := by
          rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hjlt, Nat.add_zero]
        have hmod : ((W + G) * m + j) % (W + G) = j := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
        have hjge : W ≤ j := by omega
        rw [hdiv, hmod] at hbit0
        simp only [hm, hjge, decide_true, Bool.and_true] at hbit0
        simpa [Nat.add_comm] using hbit0
      · simp [hjlt]
  rw [← hmod_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos W)

/-- Lane-by-lane addition without carry when `x, y` have no bits at or above `B * L` and each
lane sum is `< 2^B`. -/
theorem lane_add_no_carry {B L x y : Nat}
    (hx : x < 2 ^ (B * L)) (hy : y < 2 ^ (B * L))
    (hno : ∀ m < L, lane B m x + lane B m y < 2 ^ B) :
    (x + y < 2 ^ (B * L)) ∧ (∀ m < L, lane B m (x + y) = lane B m x + lane B m y) := by
  -- Prove by induction on `L`: split off the lowest `B`-bit lane (`% 2^B`, `/ 2^B`).
  induction L generalizing x y with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx hy ⊢
    refine ⟨by omega, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  | succ L ih =>
    have h0 : x % 2 ^ B + y % 2 ^ B < 2 ^ B := by
      have := hno 0 (Nat.succ_pos L)
      simpa [lane, Nat.shiftLeft_eq] using this
    have hdiv_x : x / 2 ^ B < 2 ^ (B * L) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B)]
      calc x < 2 ^ (B * (L + 1)) := hx
        _ = 2 ^ (B * L) * 2 ^ B := by rw [Nat.mul_succ, Nat.pow_add]
    have hdiv_y : y / 2 ^ B < 2 ^ (B * L) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B)]
      calc y < 2 ^ (B * (L + 1)) := hy
        _ = 2 ^ (B * L) * 2 ^ B := by rw [Nat.mul_succ, Nat.pow_add]
    have hlane_div : ∀ (z m : Nat), lane B m (z / 2 ^ B) = lane B (m + 1) z := by
      intro z m
      simp only [lane, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    have hno' : ∀ m < L, lane B m (x / 2 ^ B) + lane B m (y / 2 ^ B) < 2 ^ B := by
      intro m hm
      rw [hlane_div, hlane_div]
      exact hno (m + 1) (Nat.succ_lt_succ hm)
    obtain ⟨hsum_hi, hlane_hi⟩ := ih hdiv_x hdiv_y hno'
    have hxy_div : (x + y) / 2 ^ B = x / 2 ^ B + y / 2 ^ B := by
      have h1 := Nat.div_add_mod x (2 ^ B)
      have h2 := Nat.div_add_mod y (2 ^ B)
      have h3 : x + y = 2 ^ B * (x / 2 ^ B + y / 2 ^ B) + (x % 2 ^ B + y % 2 ^ B) := by rw [Nat.mul_add]; omega
      rw [h3, Nat.mul_add_div (Nat.two_pow_pos B), Nat.div_eq_of_lt h0, Nat.add_zero]
    have hxy_mod : (x + y) % 2 ^ B = x % 2 ^ B + y % 2 ^ B := by
      have h1 := Nat.div_add_mod x (2 ^ B)
      have h2 := Nat.div_add_mod y (2 ^ B)
      have h3 : x + y = 2 ^ B * (x / 2 ^ B + y / 2 ^ B) + (x % 2 ^ B + y % 2 ^ B) := by rw [Nat.mul_add]; omega
      rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    refine ⟨?_, ?_⟩
    · have h1 := Nat.div_add_mod (x + y) (2 ^ B)
      rw [hxy_div, hxy_mod] at h1
      have hpow : 2 ^ (B * (L + 1)) = 2 ^ B * 2 ^ (B * L) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      have : 2 ^ B * (x / 2 ^ B + y / 2 ^ B) + 2 ^ B ≤ 2 ^ B * 2 ^ (B * L) := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left _ hsum_hi
      omega
    · intro m hm
      cases m with
      | zero => simpa [lane, Nat.shiftLeft_eq] using hxy_mod
      | succ m =>
        rw [← hlane_div (x + y) m, hxy_div, hlane_hi m (Nat.lt_of_succ_lt_succ hm),
          hlane_div, hlane_div]

/-- Repeated packed addition over a list of guarded `Nat`s preserves every lane without carry. -/
theorem lane_foldl_add {W G L : Nat} (xs : List Nat)
    (hlen : xs.length < 2 ^ G)
    (hbound : ∀ x ∈ xs, x < 2 ^ ((W + G) * L) ∧ x &&& guardMask W G L = 0) :
    (xs.foldl (· + ·) 0 < 2 ^ ((W + G) * L)) ∧
    (∀ m < L, lane (W + G) m (xs.foldl (· + ·) 0) = (xs.map (lane (W + G) m)).sum) := by
  -- Prove a slightly stronger invariant tracking `lane ≤ count * 2^W`.
  suffices ∀ (acc : Nat) (k : Nat) (ys : List Nat),
      k + ys.length < 2 ^ G →
      acc < 2 ^ ((W + G) * L) →
      (∀ m < L, lane (W + G) m acc ≤ k * (2 ^ W - 1)) →
      (∀ x ∈ ys, x < 2 ^ ((W + G) * L) ∧ x &&& guardMask W G L = 0) →
      (ys.foldl (· + ·) acc < 2 ^ ((W + G) * L)) ∧
      (∀ m < L, lane (W + G) m (ys.foldl (· + ·) acc) =
        lane (W + G) m acc + (ys.map (lane (W + G) m)).sum) by
    have h0 := this 0 0 xs (by simpa using hlen) (Nat.two_pow_pos _)
      (fun m _ ↦ by simp [lane]) hbound
    refine ⟨h0.1, fun m hm ↦ ?_⟩
    simpa [lane] using h0.2 m hm
  intro acc k ys
  induction ys generalizing acc k with
  | nil =>
    intro _ hacc _ _
    exact ⟨hacc, fun m _ ↦ by simp⟩
  | cons y ys ih =>
    intro hlen' hacc hlane_acc hys
    have ⟨hy_lt, hy_g⟩ := hys y List.mem_cons_self
    have hno : ∀ m < L, lane (W + G) m acc + lane (W + G) m y < 2 ^ (W + G) := by
      intro m hm
      have h1 := hlane_acc m hm
      have h2 := lane_lt_of_guardMask hy_g hm
      have h3 : (k + 1) * 2 ^ W ≤ 2 ^ G * 2 ^ W := by
        apply Nat.mul_le_mul_right
        simp only [List.length_cons] at hlen'
        omega
      have h4 : 2 ^ G * 2 ^ W = 2 ^ (W + G) := by rw [Nat.pow_add, Nat.mul_comm]
      have h5 : k * (2 ^ W - 1) ≤ k * 2 ^ W := Nat.mul_le_mul_left k (Nat.sub_le _ _)
      have h6 : (k + 1) * 2 ^ W = k * 2 ^ W + 2 ^ W := by rw [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨hadd_lt, hadd_lane⟩ := lane_add_no_carry hacc hy_lt hno
    have hlane_acc' : ∀ m < L, lane (W + G) m (acc + y) ≤ (k + 1) * (2 ^ W - 1) := by
      intro m hm
      rw [hadd_lane m hm]
      have h1 := hlane_acc m hm
      have h2 := lane_lt_of_guardMask hy_g hm
      have h3 : lane (W + G) m y ≤ 2 ^ W - 1 := by omega
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hrest := ih (acc + y) (k + 1) (by simp only [List.length_cons] at hlen'; omega)
      hadd_lt hlane_acc' (fun x hx ↦ hys x (List.mem_cons_of_mem y hx))
    refine ⟨hrest.1, fun m hm ↦ ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hrest.2 m hm, hadd_lane m hm, Nat.add_assoc]

/-! ### Part 3: Packed Flow Balance Checker on `BTree Nat` -/

/-- Accumulate `dPlus` at nodes `0..M-1` and `flow` at `dst` into `lhsTree`,
and `dMinus` at nodes `0..M-1` and `flow` at `src` into `rhsTree`. -/
def addNodeList (d : Nat) (t : BTree Nat) (idx : Nat) : List Nat → BTree Nat
  | [] => t
  | x :: xs => addNodeList d (t.addAt d idx x) (idx + 1) xs

def addEdgesOut (d : Nat) (t : BTree Nat) : List (Nat × Nat × Nat) → BTree Nat
  | [] => t
  | (u, _, fl) :: es => addEdgesOut d (t.addAt d u fl) es

def addEdgesIn (d : Nat) (t : BTree Nat) : List (Nat × Nat × Nat) → BTree Nat
  | [] => t
  | (_, v, fl) :: es => addEdgesIn d (t.addAt d v fl) es

theorem addNodeList_get {d : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (idx : Nat) (xs : List Nat) (hbound : idx + xs.length ≤ 2 ^ d) (a : Nat) (ha : a < 2 ^ d) :
    (addNodeList d t idx xs).get d a =
      t.get d a + if h : idx ≤ a ∧ a < idx + xs.length then xs[a - idx]'(by omega) else 0 := by
  induction xs generalizing t idx with
  | nil => simp [addNodeList]
  | cons x xs ih =>
    simp only [addNodeList]
    have ht' := BTree.wellFormed_addAt ht idx x
    rw [ih ht' (idx + 1) (by simp only [List.length_cons] at hbound; omega)]
    rw [BTree.get_addAt ht idx a x]
    have hmod_a : a % 2 ^ d = a := Nat.mod_eq_of_lt ha
    have hmod_i : idx % 2 ^ d = idx := Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbound; omega)
    rw [hmod_a, hmod_i]
    by_cases heq : a = idx
    · subst heq
      split_ifs <;> simp_all; omega
    · simp only [heq, ↓reduceIte]
      split_ifs with h1 h2 h3
      · have hidx_eq : a - idx = (a - (idx + 1)) + 1 := by omega
        congr 1
        simp only [hidx_eq, List.getElem_cons_succ]
      · exfalso; simp only [List.length_cons] at h2; omega
      · exfalso; simp only [List.length_cons] at h3; omega
      · rfl

theorem addEdgesOut_get {d : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (es : List (Nat × Nat × Nat)) (hes : ∀ e ∈ es, e.1 < 2 ^ d) (a : Nat) (ha : a < 2 ^ d) :
    (addEdgesOut d t es).get d a =
      t.get d a + ((es.filter fun e ↦ e.1 == a).map fun e ↦ e.2.2).foldl (· + ·) 0 := by
  -- Helper: `foldl (+) acc xs = acc + foldl (+) 0 xs`
  have hfold : ∀ (acc : Nat) (ys : List Nat), ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + y), ih y, Nat.add_assoc]
  induction es generalizing t with
  | nil => simp [addEdgesOut]
  | cons e es ih =>
    rcases e with ⟨u, v, fl⟩
    simp only [addEdgesOut]
    have ht' := BTree.wellFormed_addAt ht u fl
    rw [ih ht' (fun x hx ↦ hes x (List.mem_cons_of_mem _ hx))]
    rw [BTree.get_addAt ht u a fl]
    have hmod_a : a % 2 ^ d = a := Nat.mod_eq_of_lt ha
    have hmod_u : u % 2 ^ d = u := Nat.mod_eq_of_lt (hes _ List.mem_cons_self)
    rw [hmod_a, hmod_u]
    by_cases h : a = u
    · subst h
      simp only [↓reduceIte, List.filter_cons, beq_self_eq_true, List.map_cons, List.foldl_cons,
        Nat.zero_add]
      rw [hfold fl, Nat.add_assoc]
    · have hne : (u == a) = false := beq_false_of_ne (Ne.symm h)
      simp only [h, ↓reduceIte, List.filter_cons, hne, Bool.false_eq_true]

theorem addEdgesIn_get {d : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (es : List (Nat × Nat × Nat)) (hes : ∀ e ∈ es, e.2.1 < 2 ^ d) (a : Nat) (ha : a < 2 ^ d) :
    (addEdgesIn d t es).get d a =
      t.get d a + ((es.filter fun e ↦ e.2.1 == a).map fun e ↦ e.2.2).foldl (· + ·) 0 := by
  have hfold : ∀ (acc : Nat) (ys : List Nat), ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + y), ih y, Nat.add_assoc]
  induction es generalizing t with
  | nil => simp [addEdgesIn]
  | cons e es ih =>
    rcases e with ⟨u, v, fl⟩
    simp only [addEdgesIn]
    have ht' := BTree.wellFormed_addAt ht v fl
    rw [ih ht' (fun x hx ↦ hes x (List.mem_cons_of_mem _ hx))]
    rw [BTree.get_addAt ht v a fl]
    have hmod_a : a % 2 ^ d = a := Nat.mod_eq_of_lt ha
    have hmod_v : v % 2 ^ d = v := Nat.mod_eq_of_lt (hes _ List.mem_cons_self)
    rw [hmod_a, hmod_v]
    by_cases h : a = v
    · subst h
      simp only [↓reduceIte, List.filter_cons, beq_self_eq_true, List.map_cons, List.foldl_cons,
        Nat.zero_add]
      rw [hfold fl, Nat.add_assoc]
    · have hne : (v == a) = false := beq_false_of_ne (Ne.symm h)
      simp only [h, ↓reduceIte, List.filter_cons, hne, Bool.false_eq_true]

/-- Boolean checker for GMP-packed multi-mode flow balance across all `L` modes and `M` nodes. -/
def checkPackedFlow (d M W G L : Nat) (dPlus dMinus : List Nat)
    (edges : List (Nat × Nat × Nat)) : Bool :=
  let mask := guardMask W G L
  let lim := 1 <<< ((W + G) * L)
  (M ≤ 1 <<< d) &&
  (dPlus.length == M) &&
  (dMinus.length == M) &&
  (edges.length + 1 < 1 <<< G) &&
  (dPlus.all fun x ↦ x < lim && (x &&& mask == 0)) &&
  (dMinus.all fun x ↦ x < lim && (x &&& mask == 0)) &&
  (edges.all fun e ↦ e.1 < M && e.2.1 < M && e.2.2 < lim && (e.2.2 &&& mask == 0)) &&
  let t0 := BTree.mkConst d 0
  let lhs := addEdgesIn d (addNodeList d t0 0 dPlus) edges
  let rhs := addEdgesOut d (addNodeList d t0 0 dMinus) edges
  lhs.checkEq d rhs

/-- **Soundness of GMP-Packed Flow Balance**: if `checkPackedFlow` returns `true`, then for
every mode `m < L` and every node `a < M`, the unpacked `m`-th mode demand equals outflow minus inflow. -/
theorem flow_balance_of_checkPackedFlow {d M W G L : Nat} {dPlus dMinus : List Nat}
    {edges : List (Nat × Nat × Nat)}
    (hok : checkPackedFlow d M W G L dPlus dMinus edges = true) :
    dPlus.length = M ∧ dMinus.length = M ∧
    (∀ e ∈ edges, e.1 < M ∧ e.2.1 < M) ∧
    (∀ m < L, ∀ a, a < M →
      ((lane (W + G) m (dPlus.getD a 0) : ℝ) - (lane (W + G) m (dMinus.getD a 0) : ℝ)) =
      (((edges.filter fun e ↦ e.1 == a).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) -
      (((edges.filter fun e ↦ e.2.1 == a).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum)) := by
  unfold checkPackedFlow at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Nat.shiftLeft_eq, one_mul] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hM, hdP⟩, hdM⟩, hlen⟩, hallP⟩, hallM⟩, hallE⟩, heq⟩ := hok
  refine ⟨hdP, hdM, fun e he ↦ ⟨(hallE e he).1.1.1, (hallE e he).1.1.2⟩, ?_⟩
  intro m hm a ha
  have ha2d : a < 2 ^ d := lt_of_lt_of_le ha hM
  have haP : a < dPlus.length := by omega
  have haM : a < dMinus.length := by omega
  have hgetP : dPlus.getD a 0 = dPlus[a]'haP := by simp [List.getD_eq_getElem?_getD, haP]
  have hgetM : dMinus.getD a 0 = dMinus[a]'haM := by simp [List.getD_eq_getElem?_getD, haM]
  rw [hgetP, hgetM]
  have ht0 := BTree.wellFormed_mkConst d 0
  have haddWF : ∀ (t : BTree Nat) (idx : Nat) (xs : List Nat),
      t.WellFormed d → (addNodeList d t idx xs).WellFormed d := by
    intro t idx xs
    induction xs generalizing t idx with
    | nil => intro h; exact h
    | cons x xs ih => intro h; exact ih _ _ (BTree.wellFormed_addAt h idx x)
  have heq_a := BTree.get_eq_of_checkEq heq a
  rw [addEdgesIn_get (haddWF _ _ _ ht0) edges
        (fun e he ↦ lt_of_lt_of_le (hallE e he).1.1.2 hM) a ha2d,
      addEdgesOut_get (haddWF _ _ _ ht0) edges
        (fun e he ↦ lt_of_lt_of_le (hallE e he).1.1.1 hM) a ha2d,
      addNodeList_get ht0 0 dPlus (by omega) a ha2d,
      addNodeList_get ht0 0 dMinus (by omega) a ha2d,
      BTree.get_mkConst] at heq_a
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, haP, haM, ↓reduceDIte] at heq_a
  let xsL : List Nat := (dPlus[a]'haP) :: ((edges.filter fun e ↦ e.2.1 == a).map fun e ↦ e.2.2)
  let xsR : List Nat := (dMinus[a]'haM) :: ((edges.filter fun e ↦ e.1 == a).map fun e ↦ e.2.2)
  have hfold_cons : ∀ (x : Nat) (ys : List Nat),
      x + ys.foldl (· + ·) 0 = (x :: ys).foldl (· + ·) 0 := by
    intro x ys
    have hfold : ∀ (acc : Nat) (zs : List Nat), zs.foldl (· + ·) acc = acc + zs.foldl (· + ·) 0 := by
      intro acc zs
      induction zs generalizing acc with
      | nil => simp
      | cons z zs ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (acc + z), ih z, Nat.add_assoc]
    simp only [List.foldl_cons, Nat.zero_add]
    exact (hfold x ys).symm
  rw [hfold_cons, hfold_cons] at heq_a
  have hlenL : xsL.length < 2 ^ G := by
    simp only [xsL, List.length_cons, List.length_map]
    have := List.length_filter_le (fun e : Nat × Nat × Nat ↦ e.2.1 == a) edges
    omega
  have hlenR : xsR.length < 2 ^ G := by
    simp only [xsR, List.length_cons, List.length_map]
    have := List.length_filter_le (fun e : Nat × Nat × Nat ↦ e.1 == a) edges
    omega
  have hboundL : ∀ x ∈ xsL, x < 2 ^ ((W + G) * L) ∧ x &&& guardMask W G L = 0 := by
    intro x hx
    simp only [xsL, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with rfl | ⟨e, ⟨he, _⟩, rfl⟩
    · exact hallP _ (List.getElem_mem _)
    · exact ⟨(hallE e he).1.2, (hallE e he).2⟩
  have hboundR : ∀ x ∈ xsR, x < 2 ^ ((W + G) * L) ∧ x &&& guardMask W G L = 0 := by
    intro x hx
    simp only [xsR, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with rfl | ⟨e, ⟨he, _⟩, rfl⟩
    · exact hallM _ (List.getElem_mem _)
    · exact ⟨(hallE e he).1.2, (hallE e he).2⟩
  have hL := (lane_foldl_add xsL hlenL hboundL).2 m hm
  have hR := (lane_foldl_add xsR hlenR hboundR).2 m hm
  have hlane_eq : (xsL.map (lane (W + G) m)).sum = (xsR.map (lane (W + G) m)).sum := by
    rw [← hL, ← hR]
    exact congrArg (lane (W + G) m) heq_a
  simp only [xsL, xsR, List.map_cons, List.sum_cons, List.map_map] at hlane_eq
  have hcast : ((lane (W + G) m (dPlus[a]'haP) +
      ((edges.filter fun e ↦ e.2.1 == a).map (lane (W + G) m ∘ fun e ↦ e.2.2)).sum : Nat) : ℝ) =
      ((lane (W + G) m (dMinus[a]'haM) +
      ((edges.filter fun e ↦ e.1 == a).map (lane (W + G) m ∘ fun e ↦ e.2.2)).sum : Nat) : ℝ) := by
    exact_mod_cast hlane_eq
  push_cast at hcast
  simp only [List.map_map, Function.comp_def] at hcast
  linarith

/-! ### Part 4: Scaled Homogeneous Bernstein Polynomials (Zero-Fraction Convolution) -/

/-- Evaluate a coefficient list `[c_0, ..., c_d]` in the scaled Bernstein basis
`∑_{i=0}^d c_i * x^i * (1 - x)^(d - i)`. -/
def evalHomog (cs : List Int) (x : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | _ =>
    let d := cs.length - 1
    (cs.zipIdx.map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum

/-- Ordinary polynomial convolution of two integer lists. -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) (xs : List Int) : List Int :=
  xs.map (c * ·)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | _ => polyAdd (polyScale a bs) (0 :: polyMul as bs)

/-- Degree-elevate a homogeneous Bernstein list by 1 (multiply by `(1 - x) + x = 1`). -/
def polyElev (xs : List Int) : List Int :=
  polyAdd xs (0 :: xs)

theorem evalHomog_add {as bs : List Int} (h : as.length = bs.length) (x : ℝ) :
    evalHomog (polyAdd as bs) x = evalHomog as x + evalHomog bs x := by
  have hlen : (polyAdd as bs).length = as.length := by
    induction as generalizing bs with
    | nil => cases bs <;> simp_all [polyAdd]
    | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs => simp only [polyAdd, List.length_cons] at h ⊢; exact congrArg Nat.succ (ih (by omega))
  -- General helper on `zipIdx` with offset `k`
  have hzip : ∀ (k d : Nat) (us vs : List Int), us.length = vs.length →
      (((polyAdd us vs).zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum =
      ((us.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum +
      ((vs.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
    intro k d us vs huv
    induction us generalizing vs k with
    | nil => cases vs <;> simp_all [polyAdd]
    | cons u us ih =>
      cases vs with
      | nil => simp at huv
      | cons v vs =>
        simp only [polyAdd, List.zipIdx_cons, List.map_cons, List.sum_cons]
        rw [ih (k + 1) vs (by simp at huv; omega)]
        push_cast; ring
  cases as with
  | nil => cases bs <;> simp_all [evalHomog, polyAdd]
  | cons a as =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      unfold evalHomog
      simp only [polyAdd, List.length_cons] at hlen ⊢
      have hlen_ab : as.length = bs.length := by simp at h; omega
      have hlen' : (polyAdd as bs).length = bs.length := by omega
      rw [hlen', hlen_ab]
      have := hzip 0 bs.length (a :: as) (b :: bs) (by simp; omega)
      simpa [polyAdd] using this

theorem evalHomog_scale (c : Int) (xs : List Int) (x : ℝ) :
    evalHomog (polyScale c xs) x = (c : ℝ) * evalHomog xs x := by
  have hzip : ∀ (k d : Nat) (us : List Int),
      (((polyScale c us).zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum =
      (c : ℝ) * ((us.zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
    intro k d us
    induction us generalizing k with
    | nil => simp [polyScale]
    | cons u us ih =>
      unfold polyScale at ih ⊢
      simp only [List.map_cons, List.zipIdx_cons, List.sum_cons]
      rw [ih (k + 1)]; push_cast; ring
  cases xs with
  | nil => simp [evalHomog, polyScale]
  | cons a as =>
    unfold evalHomog
    simp only [polyScale, List.map_cons, List.length_cons, List.length_map]
    exact hzip 0 as.length (a :: as)

theorem evalHomog_elev (xs : List Int) (hxs : xs ≠ []) (x : ℝ) :
    evalHomog (polyElev xs) x = evalHomog xs x := by
  -- Note `evalHomog (xs ++ [0]) x = (1 - x) * evalHomog xs x` and `evalHomog (0 :: xs) x = x * evalHomog xs x`!
  have hlen : (polyElev xs).length = xs.length + 1 := by
    unfold polyElev
    have : ∀ (us vs : List Int), vs.length = us.length + 1 → (polyAdd us vs).length = us.length + 1 := by
      intro us
      induction us with
      | nil => intro vs h; simp [polyAdd, h]
      | cons u us ih =>
        intro vs h
        cases vs with
        | nil => simp at h
        | cons v vs => simp only [polyAdd, List.length_cons] at h ⊢; exact congrArg Nat.succ (ih vs (by omega))
    exact this xs (0 :: xs) (by simp)
  have hpad : ∀ (k d : Nat) (us : List Int), k + us.length ≤ d + 1 →
      ((us.zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d + 1 - i)).sum =
      (1 - x) * ((us.zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
    intro k d us hkd
    induction us generalizing k with
    | nil => simp
    | cons u us ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      rw [ih (k + 1) (by simp at hkd; omega)]
      have hexp : d + 1 - k = (d - k) + 1 := by simp at hkd; omega
      rw [hexp, pow_succ]
      ring
  have hshift : ∀ (k d : Nat) (us : List Int),
      (((0 :: us).zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d + 1 - i)).sum =
      x * ((us.zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
    intro k d us
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Int.cast_zero, zero_mul, zero_add]
    induction us generalizing k with
    | nil => simp
    | cons u us ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      rw [ih (k + 1)]
      have hexp : d + 1 - (k + 1) = d - k := by omega
      rw [hexp, pow_succ]
      ring
  -- Also `polyAdd us (v :: vs)` when `vs.length = us.length` splits into `us` (with degree `d+1`) + `(v :: vs)`
  have hadd_len : ∀ (k d : Nat) (us : List Int) (v : Int) (vs : List Int), us.length = vs.length →
      (((polyAdd us (v :: vs)).zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum =
      ((us.zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum +
      (((v :: vs).zipIdx k).map fun (a, i) ↦ (a : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
    intro k d us
    induction us generalizing k with
    | nil =>
      intro v vs h
      cases vs with
      | nil => simp [polyAdd]
      | cons _ _ => simp at h
    | cons u us ih =>
      intro v vs h
      cases vs with
      | nil => simp at h
      | cons w ws =>
        simp only [polyAdd, List.zipIdx_cons, List.map_cons, List.sum_cons]
        rw [ih (k + 1) w ws (by simp at h; omega)]
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
        push_cast; ring
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons a as =>
    unfold evalHomog
    have hne : polyElev (a :: as) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    cases hpe : polyElev (a :: as) with
    | nil => exact (hne hpe).elim
    | cons c cs =>
      have hclen : cs.length = as.length + 1 := by
        rw [hpe] at hlen; simp at hlen; omega
      simp only [List.length_cons, Nat.add_sub_cancel, hclen]
      rw [← hpe]
      unfold polyElev
      rw [hadd_len 0 (as.length + 1) (a :: as) 0 (a :: as) rfl]
      rw [hpad 0 as.length (a :: as) (by simp), hshift 0 as.length (a :: as)]
      ring

theorem polyMul_length {as bs : List Int} (ha : as ≠ []) (hb : bs ≠ []) :
    (polyMul as bs).length = as.length + bs.length - 1 := by
  induction as with
  | nil => exact (ha rfl).elim
  | cons a as ih =>
    cases bs with
    | nil => exact (hb rfl).elim
    | cons b bs =>
      cases as with
      | nil =>
        have hadd_nil : ∀ xs : List Int, polyAdd xs [] = xs := by intro xs; cases xs <;> rfl
        simp [polyMul, polyScale, polyAdd, hadd_nil]
      | cons a' as' =>
        have hrec := ih (List.cons_ne_nil a' as')
        have hadd_len : ∀ (us vs : List Int), (polyAdd us vs).length = max us.length vs.length := by
          intro us
          induction us with
          | nil => intro vs; simp [polyAdd]
          | cons u us ihu =>
            intro vs; cases vs with
            | nil => simp [polyAdd]
            | cons v vs => simp only [polyAdd, List.length_cons, ihu]; omega
        simp only [polyMul, hadd_len, polyScale, List.length_map, List.length_cons] at hrec ⊢
        omega

theorem evalHomog_mul {as bs : List Int} (ha : as ≠ []) (hb : bs ≠ []) (x : ℝ) :
    evalHomog (polyMul as bs) x = evalHomog as x * evalHomog bs x := by
  -- Helper: `evalHomog (a :: as) x = a * (1 - x)^as.length + x * evalHomog as x` (when `as ≠ []`).
  have hcons : ∀ (a : Int) (us : List Int), us ≠ [] →
      evalHomog (a :: us) x = (a : ℝ) * (1 - x) ^ us.length + x * evalHomog us x := by
    intro a us hus
    cases us with
    | nil => exact (hus rfl).elim
    | cons u us' =>
      unfold evalHomog
      simp only [List.length_cons, Nat.add_sub_cancel, List.zipIdx_cons, List.map_cons,
        List.sum_cons, pow_zero, mul_one, Nat.sub_zero]
      congr 1
      have hsh : ∀ (k d : Nat) (ws : List Int),
          ((ws.zipIdx (k + 1)).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d + 1 - i)).sum =
          x * ((ws.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
        intro k d ws
        induction ws generalizing k with
        | nil => simp
        | cons w ws ihw =>
          simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
          rw [ihw (k + 1)]
          have : d + 1 - (k + 1) = d - k := by omega
          rw [this, pow_succ]; ring
      simpa [List.zipIdx_cons, List.map_cons, List.sum_cons] using hsh 0 us'.length (u :: us')
  have hadd_pad : ∀ (k d : Nat) (us vs : List Int), us.length ≤ vs.length →
      (((polyAdd us vs).zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum =
      ((us.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum +
      ((vs.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
    intro k d us
    induction us generalizing k with
    | nil => intro vs _; simp [polyAdd]
    | cons u us ih =>
      intro vs hle
      cases vs with
      | nil => simp at hle
      | cons v vs =>
        simp only [polyAdd, List.zipIdx_cons, List.map_cons, List.sum_cons]
        rw [ih (k + 1) vs (by simp at hle; omega)]
        push_cast; ring
  have hpad_pow : ∀ (m k d : Nat) (us : List Int), k + us.length ≤ d + 1 →
      ((us.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d + m - i)).sum =
      (1 - x) ^ m * ((us.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
    intro m k d us hkd
    induction us generalizing k with
    | nil => simp
    | cons u us ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      rw [ih (k + 1) (by simp at hkd; omega)]
      have hexp : d + m - k = (d - k) + m := by simp at hkd; omega
      rw [hexp, pow_add]; ring
  induction as with
  | nil => exact (ha rfl).elim
  | cons a as ih =>
    cases bs with
    | nil => exact (hb rfl).elim
    | cons b bs =>
      cases as with
      | nil =>
        -- `[a] * (b :: bs) = polyScale a (b :: bs)`
        have hpm : polyMul [a] (b :: bs) = polyScale a (b :: bs) := by
          simp only [polyMul]
          have : polyAdd (polyScale a (b :: bs)) [0] = polyScale a (b :: bs) := by
            cases bs <;> simp [polyScale, polyAdd]
          exact this
        rw [hpm, evalHomog_scale]
        simp [evalHomog]
      | cons a' as' =>
        have hne_as : a' :: as' ≠ [] := List.cons_ne_nil _ _
        have hne_bs : b :: bs ≠ [] := List.cons_ne_nil _ _
        have hih := ih hne_as
        have hlen_mul := polyMul_length hne_as hne_bs
        have hlen_full := polyMul_length (List.cons_ne_nil a (a' :: as')) hne_bs
        rw [hcons a (a' :: as') hne_as]
        -- Unfold LHS `polyMul (a :: a' :: as') (b :: bs)`
        have hne_full : polyMul (a :: a' :: as') (b :: bs) ≠ [] := by
          intro h; rw [h] at hlen_full; simp at hlen_full; omega
        conv_lhs => unfold evalHomog
        cases hpm : polyMul (a :: a' :: as') (b :: bs) with
        | nil => exact (hne_full hpm).elim
        | cons c cs =>
          have hclen : (c :: cs).length - 1 = (a' :: as').length + bs.length := by
            rw [← hpm, hlen_full]; simp
          simp only [hclen]
          rw [← hpm]
          have hpm_eq : polyMul (a :: a' :: as') (b :: bs) =
              polyAdd (polyScale a (b :: bs)) (0 :: polyMul (a' :: as') (b :: bs)) := rfl
          rw [hpm_eq]
          have hle_len : (polyScale a (b :: bs)).length ≤ (0 :: polyMul (a' :: as') (b :: bs)).length := by
            simp only [polyScale, List.length_map, List.length_cons, hlen_mul]; omega
          rw [hadd_pad 0 ((a' :: as').length + bs.length) _ _ hle_len]
          -- First term: `(1 - x) ^ (a' :: as').length * ((a : ℝ) * evalHomog (b :: bs) x)`
          have h1 : (((polyScale a (b :: bs)).zipIdx 0).map fun (c, i) ↦
              (c : ℝ) * x ^ i * (1 - x) ^ ((a' :: as').length + bs.length - i)).sum =
              (a : ℝ) * (1 - x) ^ (a' :: as').length * evalHomog (b :: bs) x := by
            have hcomm : (a' :: as').length + bs.length = bs.length + (a' :: as').length := Nat.add_comm _ _
            rw [hcomm, hpad_pow (a' :: as').length 0 bs.length (polyScale a (b :: bs)) (by simp [polyScale])]
            have hsc : (((polyScale a (b :: bs)).zipIdx 0).map fun (c, i) ↦
                (c : ℝ) * x ^ i * (1 - x) ^ (bs.length - i)).sum =
                evalHomog (polyScale a (b :: bs)) x := by
              unfold evalHomog; simp [polyScale]
            rw [hsc, evalHomog_scale]; ring
          -- Second term: `x * evalHomog (polyMul (a' :: as') (b :: bs)) x`
          have h2 : (((0 :: polyMul (a' :: as') (b :: bs)).zipIdx 0).map fun (c, i) ↦
              (c : ℝ) * x ^ i * (1 - x) ^ ((a' :: as').length + bs.length - i)).sum =
              x * evalHomog (polyMul (a' :: as') (b :: bs)) x := by
            have hne_sub : polyMul (a' :: as') (b :: bs) ≠ [] := by
              intro h; rw [h] at hlen_mul; simp at hlen_mul; omega
            have hsh : ∀ (k d : Nat) (ws : List Int),
                (((0 :: ws).zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d + 1 - i)).sum =
                x * ((ws.zipIdx k).map fun (c, i) ↦ (c : ℝ) * x ^ i * (1 - x) ^ (d - i)).sum := by
              intro k d ws
              simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Int.cast_zero, zero_mul, zero_add]
              induction ws generalizing k with
              | nil => simp
              | cons w ws ihw =>
                simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
                rw [ihw (k + 1)]
                have : d + 1 - (k + 1) = d - k := by omega
                rw [this, pow_succ]; ring
            have hd_eq : (a' :: as').length + bs.length = ((polyMul (a' :: as') (b :: bs)).length - 1) + 1 := by
              rw [hlen_mul]; simp; omega
            rw [hd_eq, hsh 0 ((polyMul (a' :: as') (b :: bs)).length - 1)]
            cases hsub : polyMul (a' :: as') (b :: bs) with
            | nil => exact (hne_sub hsub).elim
            | cons d ds => unfold evalHomog; simp
          rw [h1, h2, hih]; ring

end SquareSite.Upper.TileCertEngine
