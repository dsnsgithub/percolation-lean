import SquareSite.Upper.Tile4x5PackedFlow

/-!
# BigBucket + T4 Independent 16-Block Flow Verifier for 4×5 Certificates

Packs all 256 vertices of a bucket into a single GMP `ℕ` (`BigBucket`) with stride
`strideW = 64 * M` bits, stored in a depth-4 quaternary tree `T4 ℕ` (256 leaves).
Each of the 16 master-edge blocks `masterRaw_0 .. masterRaw_15` is verified
independently from `(zeroT4 4, zeroT4 4, 0)` and merged in a tiny glue file,
bridging directly to `∃ flowRaw, checkDirectFlow M spT smT masterRawAll flowRaw = true`.
-/

namespace SquareSite.Upper.Tile4x5BigFlow

open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5PackedFlow

/-! ## 1. Depth-4 Quaternary Tree `T4` -/

inductive T4 (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 : T4 α)

def zeroT4 : ℕ → T4 ℕ
  | 0 => .leaf 0
  | d + 1 => let z := zeroT4 d; .node z z z z

def T4.wf {α : Type} : ℕ → T4 α → Prop
  | 0, .leaf _ => True
  | d + 1, .node c0 c1 c2 c3 => c0.wf d ∧ c1.wf d ∧ c2.wf d ∧ c3.wf d
  | _, _ => False

def T4.get : ℕ → T4 ℕ → ℕ → ℕ
  | 0, .leaf v, _ => v
  | d + 1, .node c0 c1 c2 c3, i =>
    match i % 4 with
    | 0 => c0.get d (i / 4)
    | 1 => c1.get d (i / 4)
    | 2 => c2.get d (i / 4)
    | _ => c3.get d (i / 4)
  | _, _, _ => 0

def T4.addAt : ℕ → T4 ℕ → ℕ → ℕ → T4 ℕ
  | 0, .leaf v, _, w => .leaf (v + w)
  | d + 1, .node c0 c1 c2 c3, i, w =>
    match i % 4 with
    | 0 => .node (c0.addAt d (i / 4) w) c1 c2 c3
    | 1 => .node c0 (c1.addAt d (i / 4) w) c2 c3
    | 2 => .node c0 c1 (c2.addAt d (i / 4) w) c3
    | _ => .node c0 c1 c2 (c3.addAt d (i / 4) w)
  | _, t, _, _ => t

def T4.add : ℕ → T4 ℕ → T4 ℕ → T4 ℕ
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | d + 1, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    .node (a0.add d b0) (a1.add d b1) (a2.add d b2) (a3.add d b3)
  | _, t, _ => t

def T4.eqNat : ℕ → T4 ℕ → T4 ℕ → Bool
  | 0, .leaf a, .leaf b => a == b
  | d + 1, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    a0.eqNat d b0 && a1.eqNat d b1 && a2.eqNat d b2 && a3.eqNat d b3
  | _, _, _ => false

theorem zeroT4_wf : ∀ d, (zeroT4 d).wf d
  | 0 => trivial
  | d + 1 => ⟨zeroT4_wf d, zeroT4_wf d, zeroT4_wf d, zeroT4_wf d⟩

theorem zeroT4_get : ∀ d i, (zeroT4 d).get d i = 0
  | 0, _ => rfl
  | d + 1, i => by
    unfold zeroT4 T4.get
    match i % 4 with
    | 0 => exact zeroT4_get d (i / 4)
    | 1 => exact zeroT4_get d (i / 4)
    | 2 => exact zeroT4_get d (i / 4)
    | _ + 3 => exact zeroT4_get d (i / 4)

theorem T4.addAt_wf {d : ℕ} {t : T4 ℕ} (ht : t.wf d) (i w : ℕ) : (t.addAt d i w).wf d := by
  induction d generalizing t i with
  | zero => cases t with | leaf _ => trivial | node _ _ _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node c0 c1 c2 c3 =>
      rcases ht with ⟨h0, h1, h2, h3⟩
      unfold T4.addAt
      match i % 4 with
      | 0 => exact ⟨ih h0 _, h1, h2, h3⟩
      | 1 => exact ⟨h0, ih h1 _, h2, h3⟩
      | 2 => exact ⟨h0, h1, ih h2 _, h3⟩
      | _ + 3 => exact ⟨h0, h1, h2, ih h3 _⟩

theorem T4.addAt_get {d : ℕ} {t : T4 ℕ} (ht : t.wf d) (i j w : ℕ)
    (hi : i < 4 ^ d) (hj : j < 4 ^ d) :
    (t.addAt d i w).get d j = t.get d j + if j = i then w else 0 := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf v =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp [T4.addAt, T4.get]
    | node _ _ _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node c0 c1 c2 c3 =>
      rcases ht with ⟨h0, h1, h2, h3⟩
      have hpow : 4 ^ (d + 1) = 4 ^ d * 4 := by rw [Nat.pow_succ]
      have hidiv : i / 4 < 4 ^ d := by omega
      have hjdiv : j / 4 < 4 ^ d := by omega
      have himod : i % 4 < 4 := Nat.mod_lt i (by omega)
      have hjmod : j % 4 < 4 := Nat.mod_lt j (by omega)
      rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with hi4 | hi4 | hi4 | hi4 <;>
      rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with hj4 | hj4 | hj4 | hj4
      all_goals (
        simp only [T4.addAt, T4.get, hi4, hj4]
        try (have hne : j ≠ i := (by omega); simp [hne])
        try (
          have heq : (j / 4 = i / 4) ↔ (j = i) := (by omega)
          try (rw [ih h0 (i / 4) (j / 4) hidiv hjdiv]; simp [heq])
          try (rw [ih h1 (i / 4) (j / 4) hidiv hjdiv]; simp [heq])
          try (rw [ih h2 (i / 4) (j / 4) hidiv hjdiv]; simp [heq])
          try (rw [ih h3 (i / 4) (j / 4) hidiv hjdiv]; simp [heq])
        )
      )

theorem T4.add_wf {d : ℕ} {t1 t2 : T4 ℕ} (h1 : t1.wf d) (h2 : t2.wf d) : (t1.add d t2).wf d := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 with
    | leaf _ => cases t2 with | leaf _ => trivial | node _ _ _ _ => exact h2.elim
    | node _ _ _ _ => exact h1.elim
  | succ d ih =>
    cases t1 with
    | leaf _ => exact h1.elim
    | node a0 a1 a2 a3 =>
      cases t2 with
      | leaf _ => exact h2.elim
      | node b0 b1 b2 b3 =>
        rcases h1 with ⟨ha0, ha1, ha2, ha3⟩
        rcases h2 with ⟨hb0, hb1, hb2, hb3⟩
        exact ⟨ih ha0 hb0, ih ha1 hb1, ih ha2 hb2, ih ha3 hb3⟩

theorem T4.add_get {d : ℕ} {t1 t2 : T4 ℕ} (h1 : t1.wf d) (h2 : t2.wf d) (i : ℕ) :
    (t1.add d t2).get d i = t1.get d i + t2.get d i := by
  induction d generalizing t1 t2 i with
  | zero =>
    cases t1 with
    | leaf _ => cases t2 with | leaf _ => rfl | node _ _ _ _ => exact h2.elim
    | node _ _ _ _ => exact h1.elim
  | succ d ih =>
    cases t1 with
    | leaf _ => exact h1.elim
    | node a0 a1 a2 a3 =>
      cases t2 with
      | leaf _ => exact h2.elim
      | node b0 b1 b2 b3 =>
        rcases h1 with ⟨ha0, ha1, ha2, ha3⟩
        rcases h2 with ⟨hb0, hb1, hb2, hb3⟩
        unfold T4.add T4.get
        match i % 4 with
        | 0 => exact ih ha0 hb0 (i / 4)
        | 1 => exact ih ha1 hb1 (i / 4)
        | 2 => exact ih ha2 hb2 (i / 4)
        | _ + 3 => exact ih ha3 hb3 (i / 4)

theorem T4.eqNat_eq {d : ℕ} {t1 t2 : T4 ℕ} (h : t1.eqNat d t2 = true) : t1 = t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> try (cases h)
    unfold T4.eqNat at h
    rw [beq_iff_eq] at h
    rw [h]
  | succ d ih =>
    cases t1 <;> cases t2 <;> try (cases h)
    unfold T4.eqNat at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    rw [ih h0, ih h1, ih h2, ih h3]

/-! ## 2. Exact `BTree ℕ` ↔ `BigBucket` Encoding -/

def btreeWf {α : Type} : ℕ → BTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => btreeWf d l ∧ btreeWf d r
  | _, _ => False

def btreeWfOuter : ℕ → BTree (BTree ℕ) → Prop
  | 0, .leaf t => btreeWf 8 t
  | d + 1, .node l r => btreeWfOuter d l ∧ btreeWfOuter d r
  | _, _ => False

theorem zeroBTree_wf : ∀ d, btreeWf d (zeroBTree d)
  | 0 => trivial
  | d + 1 => ⟨zeroBTree_wf d, zeroBTree_wf d⟩

theorem zeroBTree_get : ∀ d i, (zeroBTree d).get d i = 0
  | 0, _ => rfl
  | d + 1, i => by
    unfold zeroBTree BTree.get
    split_ifs <;> exact zeroBTree_get d _

theorem zeroBucketTree_wfOuter : btreeWfOuter 8 zeroBucketTree := by
  have h1 : btreeWf 8 (zeroBTree 8) := zeroBTree_wf 8
  unfold zeroBucketTree
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩,
    ⟨⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩, ⟨⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩, ⟨⟨h1, h1⟩, ⟨h1, h1⟩⟩⟩⟩⟩⟩⟩⟩

theorem zeroBucketTree_get_bucket (b : ℕ) : zeroBucketTree.get 8 b = zeroBTree 8 := by
  have hstep : ∀ d (t : BTree (BTree ℕ)) i, (BTree.node t t).get (d + 1) i = t.get d (i >>> 1) := by
    intro d t i
    change (if i &&& 1 == 0 then t.get d (i >>> 1) else t.get d (i >>> 1)) = t.get d (i >>> 1)
    split_ifs <;> rfl
  unfold zeroBucketTree
  dsimp only
  rw [hstep, hstep, hstep, hstep, hstep, hstep, hstep, hstep]
  rfl

theorem zeroBucketTree_get (b lo : ℕ) : (zeroBucketTree.get 8 b).get 8 lo = 0 := by
  rw [zeroBucketTree_get_bucket b, zeroBTree_get]

theorem btreeAddAt_wf {d : ℕ} {t : BTree ℕ} (ht : btreeWf d t) (i w : ℕ) :
    btreeWf d (t.addAt d i w) := by
  induction d generalizing t i with
  | zero => cases t with | leaf _ => trivial | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      unfold BTree.addAt
      split_ifs
      · exact ⟨ih ht.1 _, ht.2⟩
      · exact ⟨ht.1, ih ht.2 _⟩

theorem btreeAddAt_get {d : ℕ} {t : BTree ℕ} (ht : btreeWf d t) (i j w : ℕ)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (t.addAt d i w).get d j = t.get d j + if j = i then w else 0 := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf v =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp [BTree.addAt, BTree.get]
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
      have hidiv : i >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      have hjdiv : j >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      have hget : ∀ (a b : BTree ℕ) k, (BTree.node a b).get (d + 1) k =
          if k &&& 1 == 0 then a.get d (k >>> 1) else b.get d (k >>> 1) := fun _ _ _ => rfl
      unfold BTree.addAt
      by_cases hi0 : (i &&& 1 == 0) = true
      · rw [ite_eq_left hi0, hget, hget]
        by_cases hj0 : (j &&& 1 == 0) = true
        · rw [ite_eq_left hj0, ite_eq_left hj0, ih ht.1 _ _ hidiv hjdiv]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have heq : (j >>> 1 = i >>> 1) ↔ (j = i) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
          simp [heq]
        · rw [ite_eq_right hj0, ite_eq_right hj0]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have hne : j ≠ i := by omega
          simp [hne]
      · rw [ite_eq_right hi0, hget, hget]
        by_cases hj0 : (j &&& 1 == 0) = true
        · rw [ite_eq_left hj0, ite_eq_left hj0]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have hne : j ≠ i := by omega
          simp [hne]
        · rw [ite_eq_right hj0, ite_eq_right hj0, ih ht.2 _ _ hidiv hjdiv]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have heq : (j >>> 1 = i >>> 1) ↔ (j = i) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
          simp [heq]

theorem btreeModify_wfOuter {d : ℕ} {t : BTree (BTree ℕ)} (ht : btreeWfOuter d t)
    (i : ℕ) (f : BTree ℕ → BTree ℕ) (hf : ∀ x, btreeWf 8 x → btreeWf 8 (f x)) :
    btreeWfOuter d (btreeModify d t i f) := by
  induction d generalizing t i with
  | zero =>
    cases t with
    | leaf x => exact hf x ht
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      unfold btreeModify
      split_ifs
      · exact ⟨ih ht.1 _, ht.2⟩
      · exact ⟨ht.1, ih ht.2 _⟩

theorem btreeModify_get_outer {d : ℕ} {t : BTree (BTree ℕ)} (ht : btreeWfOuter d t)
    (i j : ℕ) (f : BTree ℕ → BTree ℕ) (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (btreeModify d t i f).get d j = if j = i then f (t.get d i) else t.get d j := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf x =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp [btreeModify, BTree.get]
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
      have hidiv : i >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      have hjdiv : j >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      have hget : ∀ (a b : BTree (BTree ℕ)) k, (BTree.node a b).get (d + 1) k =
          if k &&& 1 == 0 then a.get d (k >>> 1) else b.get d (k >>> 1) := fun _ _ _ => rfl
      unfold btreeModify
      by_cases hi0 : (i &&& 1 == 0) = true
      · rw [ite_eq_left hi0, hget, hget, hget, ite_eq_left hi0]
        by_cases hj0 : (j &&& 1 == 0) = true
        · rw [ite_eq_left hj0, ite_eq_left hj0, ih ht.1 _ _ hidiv hjdiv]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have heq : (j >>> 1 = i >>> 1) ↔ (j = i) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
          simp [heq]
        · rw [ite_eq_right hj0, ite_eq_right hj0]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have hne : j ≠ i := by omega
          simp [hne]
      · rw [ite_eq_right hi0, hget, hget, hget, ite_eq_right hi0]
        by_cases hj0 : (j &&& 1 == 0) = true
        · rw [ite_eq_left hj0, ite_eq_left hj0]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have hne : j ≠ i := by omega
          simp [hne]
        · rw [ite_eq_right hj0, ite_eq_right hj0, ih ht.2 _ _ hidiv hjdiv]
          rw [beq_iff_eq, Nat.and_one_is_mod] at hi0 hj0
          have heq : (j >>> 1 = i >>> 1) ↔ (j = i) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
          simp [heq]

theorem btreeWfOuter_get {d : ℕ} {t : BTree (BTree ℕ)} (ht : btreeWfOuter d t) (b : ℕ) :
    btreeWf 8 (t.get d b) := by
  induction d generalizing t b with
  | zero => cases t with | leaf _ => exact ht | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      have hget : (BTree.node l r).get (d + 1) b =
          if b &&& 1 == 0 then l.get d (b >>> 1) else r.get d (b >>> 1) := rfl
      rw [hget]
      split_ifs
      · exact ih ht.1 _
      · exact ih ht.2 _

/-- Exact positional big-integer encoding of a `BTree ℕ`:
leaf `i` sits at bit offset `i * strideW`. Strictly linear in `addAt` with zero overflow assumptions. -/
def encodeBTree (strideW : ℕ) : ℕ → BTree ℕ → ℕ
  | 0, .leaf x => x
  | d + 1, .node l r =>
    encodeBTree (2 * strideW) d l + encodeBTree (2 * strideW) d r * 2 ^ strideW
  | _, _ => 0

theorem encodeBTree_zero (strideW : ℕ) : ∀ d, encodeBTree strideW d (zeroBTree d) = 0
  | 0 => rfl
  | d + 1 => by
    unfold zeroBTree encodeBTree
    rw [encodeBTree_zero (2 * strideW) d]
    simp

theorem encodeBTree_zeroBucketTree (strideW b : ℕ) :
    encodeBTree strideW 8 (zeroBucketTree.get 8 b) = 0 := by
  rw [zeroBucketTree_get_bucket b, encodeBTree_zero]

theorem encodeBTree_addAt {strideW d : ℕ} {t : BTree ℕ} (ht : btreeWf d t)
    (lo w : ℕ) (hlo : lo < 2 ^ d) :
    encodeBTree strideW d (t.addAt d lo w) =
      encodeBTree strideW d t + w * 2 ^ (lo * strideW) := by
  induction d generalizing strideW t lo with
  | zero =>
    cases t with
    | leaf x =>
      have h0 : lo = 0 := by omega
      subst h0
      simp [BTree.addAt, encodeBTree]
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
      have hdiv : lo >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      unfold BTree.addAt
      split_ifs with hbit
      · unfold encodeBTree
        rw [ih ht.1 (lo >>> 1) hdiv]
        rw [beq_iff_eq, Nat.and_one_is_mod] at hbit
        have hexp : (lo >>> 1) * (2 * strideW) = lo * strideW := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
          have : lo = 2 * (lo / 2) := by omega
          conv_rhs => rw [this]
          ring
        rw [hexp]
        omega
      · unfold encodeBTree
        rw [ih ht.2 (lo >>> 1) hdiv]
        rw [beq_iff_eq, Nat.and_one_is_mod] at hbit
        have hexp : (lo >>> 1) * (2 * strideW) + strideW = lo * strideW := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
          have : lo = 2 * (lo / 2) + 1 := by omega
          conv_rhs => rw [this]
          ring
        rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, hexp]
        omega

private theorem nat_add_eq_or_of_disjoint {a b : ℕ}
    (h : ∀ m, (a.testBit m && b.testBit m) = false) :
    ∀ m, (a + b).testBit m = (a.testBit m || b.testBit m) := by
  have heq : ∀ n, ∀ (a b : ℕ), a + b ≤ n → (∀ m, (a.testBit m && b.testBit m) = false) → a + b = a ||| b := by
    intro n; induction n with
    | zero => intro a b hle _; have ha : a = 0 := (by omega); have hb : b = 0 := (by omega); rw [ha, hb]; rfl
    | succ n ih =>
      intro a b hle hdisj
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩; rfl
      · have h0 := hdisj 0
        rw [Nat.testBit_zero, Nat.testBit_zero] at h0
        have hdisj_div : ∀ m, ((a / 2).testBit m && (b / 2).testBit m) = false := by
          intro m
          have hm := hdisj (m + 1)
          rwa [Nat.testBit_succ, Nat.testBit_succ] at hm
        have hle' : a / 2 + b / 2 ≤ n := by omega
        have hih := ih (a / 2) (b / 2) hle' hdisj_div
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h0 ⊢ <;> omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
          have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by
            have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h0 <;> omega
          rw [hdiv_add, hih, Nat.testBit_or]
  have hsum := heq (a + b) a b (le_refl _) h
  intro m
  rw [hsum, Nat.testBit_or]

private theorem mul_add_div_right (a b c : ℕ) (hc : 0 < c) : (a * c + b) / c = a + b / c := by
  rw [Nat.mul_comm, Nat.mul_add_div hc]

theorem encodeBTree_testBit {strideW d : ℕ} (hsw : 0 < strideW) {t : BTree ℕ}
    (ht : btreeWf d t) (hb : ∀ i < 2 ^ d, t.get d i < 2 ^ strideW) (m : ℕ) :
    (encodeBTree strideW d t).testBit m =
      if m / strideW < 2 ^ d then (t.get d (m / strideW)).testBit (m % strideW) else false := by
  induction d generalizing strideW t m with
  | zero =>
    cases t with
    | leaf x =>
      unfold encodeBTree
      have hx : x < 2 ^ strideW := hb 0 (by omega)
      by_cases hm : m / strideW < 1
      · have hmlt : m < strideW := by
          by_contra hge
          have hge' : strideW ≤ m := by omega
          have : 1 ≤ m / strideW := Nat.div_pos hge' hsw
          omega
        simp [hm, Nat.mod_eq_of_lt hmlt, BTree.get]
      · simp only [Nat.pow_zero, ite_eq_right hm]
        have hmge : strideW ≤ m := by
          by_contra hlt
          have hlt' : m < strideW := by omega
          have : m / strideW = 0 := Nat.div_eq_of_lt hlt'
          omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hmge))
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      unfold encodeBTree
      have hsw2 : 0 < 2 * strideW := by omega
      have hpow2 : 2 ^ strideW ≤ 2 ^ (2 * strideW) := Nat.pow_le_pow_right (by omega) (by omega)
      have hget_step : ∀ k, (BTree.node l r).get (d + 1) k =
          if k &&& 1 == 0 then l.get d (k >>> 1) else r.get d (k >>> 1) := fun _ => rfl
      have hbl : ∀ i < 2 ^ d, l.get d i < 2 ^ strideW := by
        intro i hi
        have h2i : 2 * i < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have h := hb (2 * i) h2i
        have hg : (BTree.node l r).get (d + 1) (2 * i) = l.get d i := by
          rw [hget_step]
          have h0 : (2 * i &&& 1 == 0) = true := by rw [beq_iff_eq, Nat.and_one_is_mod]; omega
          rw [ite_eq_left h0, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          have : 2 * i / 2 = i := by omega
          rw [this]
        rwa [hg] at h
      have hbr : ∀ i < 2 ^ d, r.get d i < 2 ^ strideW := by
        intro i hi
        have h2i : 2 * i + 1 < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have h := hb (2 * i + 1) h2i
        have hg : (BTree.node l r).get (d + 1) (2 * i + 1) = r.get d i := by
          rw [hget_step]
          have h0 : ¬((2 * i + 1 &&& 1 == 0) = true) := by rw [beq_iff_eq, Nat.and_one_is_mod]; omega
          rw [ite_eq_right h0, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          have : (2 * i + 1) / 2 = i := by omega
          rw [this]
        rwa [hg] at h
      have hbl2 : ∀ i < 2 ^ d, l.get d i < 2 ^ (2 * strideW) := fun i hi => lt_of_lt_of_le (hbl i hi) hpow2
      have hbr2 : ∀ i < 2 ^ d, r.get d i < 2 ^ (2 * strideW) := fun i hi => lt_of_lt_of_le (hbr i hi) hpow2
      have hL : ∀ k, (encodeBTree (2 * strideW) d l).testBit k =
          if k / (2 * strideW) < 2 ^ d then (l.get d (k / (2 * strideW))).testBit (k % (2 * strideW)) else false :=
        fun k => ih hsw2 ht.1 hbl2 k
      have hR : ∀ k, (encodeBTree (2 * strideW) d r * 2 ^ strideW).testBit k =
          if k < strideW then false
          else if (k - strideW) / (2 * strideW) < 2 ^ d then
            (r.get d ((k - strideW) / (2 * strideW))).testBit ((k - strideW) % (2 * strideW))
          else false := by
        intro k
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
        by_cases hk : strideW ≤ k
        · have hnot : ¬ (k < strideW) := by omega
          simp only [hk, decide_true, Bool.true_and, hnot, ↓reduceIte]
          exact ih hsw2 ht.2 hbr2 (k - strideW)
        · have hlt : k < strideW := by omega
          simp [hk, hlt]
      have hdiv2 : ∀ k, k / (2 * strideW) = (k / strideW) / 2 := by
        intro k; rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
      have hrew_even : ∀ k, (k / strideW) % 2 = 0 →
          k = (k / strideW / 2) * (2 * strideW) + k % strideW := by
        intro k hpar
        have hq := Nat.div_add_mod k strideW
        have h1 : (k / strideW / 2) * (2 * strideW) = strideW * (k / strideW) := by
          have : k / strideW = 2 * (k / strideW / 2) := by omega
          calc (k / strideW / 2) * (2 * strideW)
              = strideW * (2 * (k / strideW / 2)) := by ring
            _ = strideW * (k / strideW) := by rw [← this]
        rw [h1]; omega
      have hrew_even_sub : ∀ k, strideW ≤ k → (k / strideW) % 2 = 0 →
          k - strideW = (k / strideW / 2 - 1) * (2 * strideW) + (strideW + k % strideW) := by
        intro k hk hpar
        have hev := hrew_even k hpar
        have hpos : 1 ≤ k / strideW := Nat.div_pos hk hsw
        have hpos2 : 1 ≤ k / strideW / 2 := by omega
        have h1 : (k / strideW / 2 - 1) * (2 * strideW) + 2 * strideW = (k / strideW / 2) * (2 * strideW) := by
          conv_lhs => rhs; rw [← Nat.one_mul (2 * strideW)]
          rw [← Nat.add_mul, Nat.sub_add_cancel hpos2]
        rw [← h1] at hev; omega
      have hrew_odd : ∀ k, (k / strideW) % 2 ≠ 0 →
          k = (k / strideW / 2) * (2 * strideW) + (strideW + k % strideW) := by
        intro k hpar
        have hq := Nat.div_add_mod k strideW
        have h1 : strideW * (k / strideW) = (k / strideW / 2) * (2 * strideW) + strideW := by
          have : k / strideW = 2 * (k / strideW / 2) + 1 := by omega
          calc strideW * (k / strideW)
              = strideW * (2 * (k / strideW / 2) + 1) := by conv_lhs => rw [this]
            _ = (k / strideW / 2) * (2 * strideW) + strideW := by ring
        rw [h1] at hq; omega
      have hdisj : ∀ k, ((encodeBTree (2 * strideW) d l).testBit k &&
          (encodeBTree (2 * strideW) d r * 2 ^ strideW).testBit k) = false := by
        intro k
        rw [hL k, hR k]
        by_cases hk : k < strideW
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          by_cases hpar : (k / strideW) % 2 = 0
          · suffices hrf : (if (k - strideW) / (2 * strideW) < 2 ^ d then
                (r.get d ((k - strideW) / (2 * strideW))).testBit ((k - strideW) % (2 * strideW))
                else false) = false by rw [hrf, Bool.and_false]
            split_ifs with hlt
            · apply Nat.testBit_lt_two_pow
              have hge : strideW ≤ (k - strideW) % (2 * strideW) := by
                rw [hrew_even_sub k (by omega) hpar, Nat.mul_add_mod_self_right,
                  Nat.mod_eq_of_lt (by have := Nat.mod_lt k hsw; omega)]
                omega
              exact lt_of_lt_of_le (hbr _ hlt) (Nat.pow_le_pow_right (by omega) hge)
            · rfl
          · suffices hlf : (if k / (2 * strideW) < 2 ^ d then
                (l.get d (k / (2 * strideW))).testBit (k % (2 * strideW))
                else false) = false by rw [hlf, Bool.false_and]
            split_ifs with hlt
            · apply Nat.testBit_lt_two_pow
              have hge : strideW ≤ k % (2 * strideW) := by
                rw [hrew_odd k hpar, Nat.mul_add_mod_self_right,
                  Nat.mod_eq_of_lt (by have := Nat.mod_lt k hsw; omega)]
                omega
              exact lt_of_lt_of_le (hbl _ hlt) (Nat.pow_le_pow_right (by omega) hge)
            · rfl
      rw [nat_add_eq_or_of_disjoint hdisj m, hL m, hR m]
      by_cases hpar : (m / strideW) % 2 = 0
      · have hright : (if m < strideW then false
            else if (m - strideW) / (2 * strideW) < 2 ^ d then
              (r.get d ((m - strideW) / (2 * strideW))).testBit ((m - strideW) % (2 * strideW))
            else false) = false := by
          split_ifs with hlt1 hlt2
          · rfl
          · apply Nat.testBit_lt_two_pow
            have hge : strideW ≤ (m - strideW) % (2 * strideW) := by
              rw [hrew_even_sub m (by omega) hpar, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt (by have := Nat.mod_lt m hsw; omega)]
              omega
            exact lt_of_lt_of_le (hbr _ hlt2) (Nat.pow_le_pow_right (by omega) hge)
          · rfl
        rw [hright, Bool.or_false]
        have hdiv : m / (2 * strideW) = (m / strideW) / 2 := hdiv2 m
        have hmod : m % (2 * strideW) = m % strideW := by
          conv_lhs => rw [hrew_even m hpar]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hsw; omega)]
        have hlt_iff : m / (2 * strideW) < 2 ^ d ↔ m / strideW < 2 ^ (d + 1) := by
          rw [hdiv, Nat.pow_succ]; omega
        have hget : (BTree.node l r).get (d + 1) (m / strideW) = l.get d ((m / strideW) / 2) := by
          rw [hget_step]
          have h0 : (m / strideW &&& 1 == 0) = true := by
            rw [beq_iff_eq, Nat.and_one_is_mod]; exact hpar
          rw [ite_eq_left h0, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        rw [hget, hmod, hdiv]
        by_cases hc : m / strideW < 2 ^ (d + 1)
        · have hc' : (m / strideW) / 2 < 2 ^ d := by rw [← hdiv]; exact hlt_iff.mpr hc
          simp [hc, hc']
        · have hc' : ¬ ((m / strideW) / 2 < 2 ^ d) := by rw [← hdiv]; intro h; exact hc (hlt_iff.mp h)
          simp [hc, hc']
      · have hge_sw : strideW ≤ m := by
          by_contra hlt
          have hlt' : m < strideW := by omega
          have : m / strideW = 0 := Nat.div_eq_of_lt hlt'
          omega
        have hnotlt : ¬ (m < strideW) := by omega
        have hleft : (if m / (2 * strideW) < 2 ^ d then
            (l.get d (m / (2 * strideW))).testBit (m % (2 * strideW)) else false) = false := by
          split_ifs with hlt
          · apply Nat.testBit_lt_two_pow
            have hge : strideW ≤ m % (2 * strideW) := by
              rw [hrew_odd m hpar, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt (by have := Nat.mod_lt m hsw; omega)]
              omega
            exact lt_of_lt_of_le (hbl _ hlt) (Nat.pow_le_pow_right (by omega) hge)
          · rfl
        rw [hleft, Bool.false_or, ite_eq_right hnotlt]
        have hsub_rew : m - strideW = ((m / strideW) / 2) * (2 * strideW) + m % strideW := by
          have := hrew_odd m hpar; omega
        have hdiv : (m - strideW) / (2 * strideW) = (m / strideW) / 2 := by
          have hmlt : m % strideW < 2 * strideW := by have := Nat.mod_lt m hsw; omega
          rw [hsub_rew, mul_add_div_right _ _ _ hsw2, Nat.div_eq_of_lt hmlt, Nat.add_zero]
        have hmod : (m - strideW) % (2 * strideW) = m % strideW := by
          rw [hsub_rew, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by have := Nat.mod_lt m hsw; omega)]
        have hlt_iff : (m / strideW) / 2 < 2 ^ d ↔ m / strideW < 2 ^ (d + 1) := by
          rw [Nat.pow_succ]; omega
        have hget : (BTree.node l r).get (d + 1) (m / strideW) = r.get d ((m / strideW) / 2) := by
          rw [hget_step]
          have h0 : ¬((m / strideW &&& 1 == 0) = true) := by
            rw [beq_iff_eq, Nat.and_one_is_mod]; exact hpar
          rw [ite_eq_right h0, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        rw [hdiv, hmod, hget]
        by_cases hc : m / strideW < 2 ^ (d + 1)
        · simp [hc, hlt_iff.mpr hc]
        · have hc' : ¬ ((m / strideW) / 2 < 2 ^ d) := fun h => hc (hlt_iff.mp h)
          simp [hc, hc']

theorem encodeBTree_lt {strideW d : ℕ} (hsw : 0 < strideW) {t : BTree ℕ}
    (ht : btreeWf d t) (hb : ∀ i < 2 ^ d, t.get d i < 2 ^ strideW) :
    encodeBTree strideW d t < 2 ^ (2 ^ d * strideW) := by
  by_contra hge
  have hge' : 2 ^ (2 ^ d * strideW) ≤ encodeBTree strideW d t := by omega
  have hne : encodeBTree strideW d t / 2 ^ (2 ^ d * strideW) ≠ 0 := by
    have := Nat.div_pos hge' (Nat.two_pow_pos (2 ^ d * strideW)); omega
  have hex : ∃ j, (encodeBTree strideW d t / 2 ^ (2 ^ d * strideW)).testBit j = true := by
    by_contra hall
    apply hne
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit]
    cases hb' : (encodeBTree strideW d t / 2 ^ (2 ^ d * strideW)).testBit j
    · rfl
    · exfalso; exact hall ⟨j, hb'⟩
  rcases hex with ⟨j, hj⟩
  rw [Nat.testBit_div_two_pow, encodeBTree_testBit hsw ht hb] at hj
  have hnot : ¬ ((j + 2 ^ d * strideW) / strideW < 2 ^ d) := by
    rw [Nat.add_mul_div_right _ _ hsw]; exact Nat.not_lt.mpr (Nat.le_add_left _ _)
  rw [ite_eq_right hnot] at hj
  cases hj

theorem encodeBTree_slice {strideW d : ℕ} (hsw : 0 < strideW) {t : BTree ℕ}
    (ht : btreeWf d t) (hb : ∀ i < 2 ^ d, t.get d i < 2 ^ strideW)
    (k : ℕ) (hk : k < 2 ^ d) :
    (encodeBTree strideW d t / 2 ^ (k * strideW)) % 2 ^ strideW = t.get d k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < strideW
  · simp only [hj, decide_true, Bool.true_and]
    rw [encodeBTree_testBit hsw ht hb, Nat.add_comm]
    have hdiv : (k * strideW + j) / strideW = k := by
      rw [mul_add_div_right _ _ _ hsw, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (k * strideW + j) % strideW = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod, ite_eq_left hk]
  · simp only [hj, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb k hk) (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ## 3. Fast BigBucket Flow Accumulator -/

/-- Accumulate one chunk of up to 64 edges into delta `BigBucket`s `(ob, ib)` and total weight `sw`. -/
def accumBigBlock (powW strideW : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, _, pw, ob, ib, sw =>
    if pw == 0 then some (ob, ib, sw) else none
  | _ + 1, _, 0, pw, ob, ib, sw =>
    if pw == 0 then some (ob, ib, sw) else none
  | n + 1, uv, mask, pw, ob, ib, sw =>
    if (mask &&& 1) == 0 then
      accumBigBlock powW strideW n (uv / 65536) (mask >>> 1) pw ob ib sw
    else
      let e := uv % 65536
      let w := pw % powW
      let ob' := ob + (w <<< ((e % 256) * strideW))
      let ib' := ib + (w <<< ((e / 256) * strideW))
      accumBigBlock powW strideW n (uv / 65536) (mask >>> 1) (pw / powW) ob' ib' (sw + w)

/-- Accumulate a list of master-edge chunks into `(ot, it : T4 ℕ)` and total weight `sw`. -/
def accumMasterBigFlow (powW strideW gMask gMask64 : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) →
    T4 ℕ → T4 ℕ → ℕ → Option (T4 ℕ × T4 ℕ × ℕ)
  | [], [], ot, it, sw => some (ot, it, sw)
  | (bU, bV, n, uv, _) :: rs, (mask, pw) :: fs, ot, it, sw =>
    if mask == 0 && pw == 0 then
      accumMasterBigFlow powW strideW gMask gMask64 rs fs ot it sw
    else if (bU < 256) && (bV < 256) && (n <= 64) && (pw &&& gMask64 == 0) then
      match accumBigBlock powW strideW n uv mask pw 0 0 sw with
      | none => none
      | some (dob, dib, sw1) =>
        if sw1 &&& gMask == 0 then
          accumMasterBigFlow powW strideW gMask gMask64 rs fs
            (ot.addAt 4 bU dob) (it.addAt 4 bV dib) sw1
        else none
    else none
  | _, _, _, _, _ => none

/-- Check one block `masterPart` against precomputed `(otOut, itOut, swOut)`. -/
def checkBigBlockPart (M : ℕ)
    (masterPart : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (flowPacked : List (ℕ × ℕ))
    (otOut itOut : T4 ℕ) (swOut : ℕ) : Bool :=
  let strideW := 64 * M
  let powW := 1 <<< strideW
  let gMask := guardMask 54 10 M
  let gMask64 := guardMask 54 10 (64 * M)
  match accumMasterBigFlow powW strideW gMask gMask64 masterPart flowPacked (zeroT4 4) (zeroT4 4) 0 with
  | none => false
  | some (ot', it', sw') =>
    (sw' == swOut) && ot'.eqNat 4 otOut && it'.eqNat 4 itOut

/-! ## 4. Fast Final Balance Checker on `T4 ℕ` BigBuckets -/

def checkBucketBigRec (M strideW : ℕ) (spB smB : BTree ℕ) (skipZero : Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, ob, ib =>
    if skipZero && (lo == 0) then true
    else swarLe 64 M (spB.get 8 lo + ib) (smB.get 8 lo + ob)
  | d + 1, lo, ob, ib =>
    if ob == 0 && ib == 0 then
      checkBucketBigRec M strideW spB smB skipZero d lo 0 0 &&
      checkBucketBigRec M strideW spB smB false d (lo + (1 <<< d)) 0 0
    else
      let halfShift := (1 <<< d) * strideW
      let obL := ob % (1 <<< halfShift)
      let obH := ob >>> halfShift
      let ibL := ib % (1 <<< halfShift)
      let ibH := ib >>> halfShift
      checkBucketBigRec M strideW spB smB skipZero d lo obL ibL &&
      checkBucketBigRec M strideW spB smB false d (lo + (1 <<< d)) obH ibH

def checkAllBucketsBig (M strideW : ℕ) (spT smT : BTree (BTree ℕ)) (ot4 it4 : T4 ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    checkBucketBigRec M strideW (spT.get 8 b) (smT.get 8 b) (b == 0) 8 0 (ot4.get 4 b) (it4.get 4 b) &&
    checkAllBucketsBig M strideW spT smT ot4 it4 b

def checkFinalBig (M : ℕ) (spT smT : BTree (BTree ℕ)) (ot4 it4 : T4 ℕ) (swTotal : ℕ) : Bool :=
  let strideW := 64 * M
  let powW := 1 <<< strideW
  let gMask := guardMask 54 10 M
  (0 < M) &&
  (swTotal < powW) &&
  (swTotal &&& gMask == 0) &&
  checkOuterDemandsTree gMask powW 8 spT &&
  checkOuterDemandsTree gMask powW 8 smT &&
  checkAllBucketsBig M strideW spT smT ot4 it4 202

/-! ## 5. Soundness Proofs -/

private theorem guardMask_of_lanes' {M x : ℕ}
    (h : ∀ m < M, lane 64 m x < 2 ^ 54) :
    x &&& guardMask 54 10 M = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10), Nat.zero_testBit]
  by_cases hm : k / 64 < M
  · by_cases hj : 54 ≤ k % 64
    · simp only [show 54 + 10 = 64 from rfl, hm, hj, decide_true, Bool.and_true]
      have hlt := h (k / 64) hm
      unfold lane at hlt
      rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow] at hlt
      have hbit : (x / 2 ^ (64 * (k / 64)) % 2 ^ 64).testBit (k % 64) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hj))
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at hbit
      have hmodlt : k % 64 < 64 := Nat.mod_lt k (by omega)
      have hk : k % 64 + 64 * (k / 64) = k := Nat.mod_add_div k 64
      rw [hk] at hbit
      simpa [hmodlt] using hbit
    · simp [show 54 + 10 = 64 from rfl, hj]
  · simp [show 54 + 10 = 64 from rfl, hm]

private theorem guardMask_slice_mod' {M k pw : ℕ}
    (h : pw &&& guardMask 54 10 ((k + 1) * M) = 0) :
    (pw % 2 ^ (64 * M)) &&& guardMask 54 10 M = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, testBit_guardMask (by omega : 0 < 54 + 10),
    Nat.zero_testBit]
  by_cases hlt : j < 64 * M
  · have hdiv : j / 64 < (k + 1) * M := by
      have : j / 64 < M := by omega
      have : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos k)
      omega
    have hb : (pw &&& guardMask 54 10 ((k + 1) * M)).testBit j = false := by rw [h]; simp
    rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb
    simp only [show 54 + 10 = 64 from rfl, hlt, decide_true, Bool.true_and]
    by_cases hj : 54 ≤ j % 64
    · simp only [show 54 + 10 = 64 from rfl, hdiv, hj, decide_true, Bool.and_true] at hb
      simp [hb]
    · simp [hj]
  · simp [hlt]

private theorem guardMask_slice_div' {M k pw : ℕ}
    (h : pw &&& guardMask 54 10 ((k + 1) * M) = 0) :
    (pw / 2 ^ (64 * M)) &&& guardMask 54 10 (k * M) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_div_two_pow, testBit_guardMask (by omega : 0 < 54 + 10),
    Nat.zero_testBit]
  by_cases hdiv : j / 64 < k * M
  · by_cases hj : 54 ≤ j % 64
    · have hb : (pw &&& guardMask 54 10 ((k + 1) * M)).testBit (64 * M + j) = false := by
        rw [h]; simp
      rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb
      have hdiv2 : (64 * M + j) / 64 = M + j / 64 := by
        rw [Nat.mul_add_div (by omega : 0 < 64)]
      have hmod2 : (64 * M + j) % 64 = j % 64 := by
        rw [Nat.mul_add_mod]
      have hlt2 : M + j / 64 < (k + 1) * M := by
        rw [Nat.succ_mul]; omega
      simp only [show 54 + 10 = 64 from rfl, hdiv2, hmod2, hlt2, hj, decide_true,
        Bool.and_true] at hb
      simp only [show 54 + 10 = 64 from rfl, hdiv, hj, decide_true, Bool.and_true]
      simpa [Nat.add_comm] using hb
    · simp [show 54 + 10 = 64 from rfl, hj]
  · simp [show 54 + 10 = 64 from rfl, hdiv]

private theorem lane_sub_no_borrow {M a b : ℕ}
    (hle : b ≤ a) (hlanes : ∀ m < M, lane 64 m b ≤ lane 64 m a) :
    ∀ m < M, lane 64 m (a - b) = lane 64 m a - lane 64 m b := by
  have hdiv : ∀ j ≤ M, b / 2 ^ (64 * j) ≤ a / 2 ^ (64 * j) ∧
      (a - b) / 2 ^ (64 * j) = a / 2 ^ (64 * j) - b / 2 ^ (64 * j) := by
    intro j; induction j with
    | zero => intro _; simp [hle]
    | succ j ihj =>
      intro hj
      obtain ⟨hge, hsub⟩ := ihj (by omega)
      have hlj := hlanes j (by omega)
      unfold lane at hlj
      rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow] at hlj
      have hpow_j : 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow_j, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsub]
      set A := a / 2 ^ (64 * j)
      set B := b / 2 ^ (64 * j)
      have hA := Nat.div_add_mod A (2 ^ 64)
      have hB := Nat.div_add_mod B (2 ^ 64)
      have hdiv_le : B / 2 ^ 64 ≤ A / 2 ^ 64 := by omega
      refine ⟨hdiv_le, ?_⟩
      have hrew : A - B = (A / 2 ^ 64 - B / 2 ^ 64) * 2 ^ 64 + (A % 2 ^ 64 - B % 2 ^ 64) := by
        have : (A / 2 ^ 64 - B / 2 ^ 64) * 2 ^ 64 + B / 2 ^ 64 * 2 ^ 64 = A / 2 ^ 64 * 2 ^ 64 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hdiv_le]
        omega
      have hmod_lt : A % 2 ^ 64 - B % 2 ^ 64 < 2 ^ 64 := by
        have := Nat.mod_lt A (by norm_num : 0 < 2 ^ 64); omega
      rw [hrew, mul_add_div_right _ _ _ (by norm_num : 0 < 2 ^ 64),
        Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  intro m hm
  have hsubm := (hdiv m (by omega)).2
  have hge := (hdiv m (by omega)).1
  have hlm := hlanes m hm
  unfold lane at hlm ⊢
  simp only [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow] at hlm ⊢
  rw [hsubm]
  set A := a / 2 ^ (64 * m)
  set B := b / 2 ^ (64 * m)
  have hA := Nat.div_add_mod A (2 ^ 64)
  have hB := Nat.div_add_mod B (2 ^ 64)
  have hdiv_le : B / 2 ^ 64 ≤ A / 2 ^ 64 := by omega
  have hrew : A - B = (A / 2 ^ 64 - B / 2 ^ 64) * 2 ^ 64 + (A % 2 ^ 64 - B % 2 ^ 64) := by
    have : (A / 2 ^ 64 - B / 2 ^ 64) * 2 ^ 64 + B / 2 ^ 64 * 2 ^ 64 = A / 2 ^ 64 * 2 ^ 64 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdiv_le]
    omega
  have hmod_lt : A % 2 ^ 64 - B % 2 ^ 64 < 2 ^ 64 := by
    have := Nat.mod_lt A (by norm_num : 0 < 2 ^ 64); omega
  rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod_lt]

private theorem accumBlockFlow_mask_zero' (gMask : ℕ) :
    ∀ n uv ob ib sw, accumBlockFlow gMask n uv 0 [] ob ib sw = some (ob, ib, sw) := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih => intros; unfold accumBlockFlow; simp [ih]

private theorem accumBigBlock_sound (M : ℕ)
    {n uv mask pw ob0 ib0 dob dib sw0 sw1 : ℕ}
    (hsw0_lt : sw0 < 2 ^ (64 * M))
    (hsw0_lanes : ∀ m < M, lane 64 m sw0 + n * 2 ^ 54 < 2 ^ 64)
    (hpw_gm : pw &&& guardMask 54 10 (n * M) = 0)
    (h : accumBigBlock (1 <<< (64 * M)) (64 * M) n uv mask pw ob0 ib0 sw0 = some (dob, dib, sw1)) :
    sw1 < 2 ^ (64 * M) ∧
    sw0 ≤ sw1 ∧
    (∀ m < M, lane 64 m sw0 ≤ lane 64 m sw1) ∧
    (∀ w ∈ unpackFlowBlock (1 <<< (64 * M)) n mask pw,
      (w < 1 <<< (64 * M)) ∧ (w &&& guardMask 54 10 M == 0) = true) ∧
    (ob0 ≤ dob ∧ ib0 ≤ dib) ∧
    (∀ (obt0 ibt0 : BTree ℕ) (swBase : ℕ),
      btreeWf 8 obt0 → btreeWf 8 ibt0 →
      swBase < 2 ^ (64 * M) →
      (∀ m < M, lane 64 m swBase + (lane 64 m sw1 - lane 64 m sw0) < 2 ^ 54) →
      ∃ obt1 ibt1,
        btreeWf 8 obt1 ∧ btreeWf 8 ibt1 ∧
        accumBlockFlow (guardMask 54 10 M) n uv mask
          (unpackFlowBlock (1 <<< (64 * M)) n mask pw) obt0 ibt0 swBase =
          some (obt1, ibt1, swBase + (sw1 - sw0)) ∧
        encodeBTree (64 * M) 8 obt1 = encodeBTree (64 * M) 8 obt0 + (dob - ob0) ∧
        encodeBTree (64 * M) 8 ibt1 = encodeBTree (64 * M) 8 ibt0 + (dib - ib0) ∧
        (∀ lo < 256, obt1.get 8 lo ≤ obt0.get 8 lo + (sw1 - sw0)) ∧
        (∀ lo < 256, ibt1.get 8 lo ≤ ibt0.get 8 lo + (sw1 - sw0))) := by
  induction n generalizing uv mask pw ob0 ib0 sw0 with
  | zero =>
    unfold accumBigBlock at h
    split_ifs at h with hpw
    injection h with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
    refine ⟨hsw0_lt, le_refl _, fun _ _ => le_refl _, by simp [unpackFlowBlock], ⟨le_refl _, le_refl _⟩, ?_⟩
    intro obt0 ibt0 swBase hobt hibt _ _
    refine ⟨obt0, ibt0, hobt, hibt, ?_, by simp, by simp, fun _ _ => by omega, fun _ _ => by omega⟩
    simp [accumBlockFlow, unpackFlowBlock]
  | succ n ih =>
    cases mask with
    | zero =>
      simp only [accumBigBlock] at h
      split_ifs at h with hpw
      injection h with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
      refine ⟨hsw0_lt, le_refl _, fun _ _ => le_refl _, by simp [unpackFlowBlock], ⟨le_refl _, le_refl _⟩, ?_⟩
      intro obt0 ibt0 swBase hobt hibt _ _
      refine ⟨obt0, ibt0, hobt, hibt, ?_, by simp, by simp, fun _ _ => by omega, fun _ _ => by omega⟩
      simp only [Nat.sub_self, Nat.add_zero, unpackFlowBlock, beq_self_eq_true, ↓reduceIte]
      exact accumBlockFlow_mask_zero' _ (n + 1) uv obt0 ibt0 swBase
    | succ mask' =>
      have hmask_ne : (mask' + 1 == 0) = false := by simp
      simp only [accumBigBlock] at h
      unfold unpackFlowBlock
      rw [hmask_ne, ite_eq_right (by decide)]
      set mask := mask' + 1
      split_ifs at h with hbit
      · have hbit_mod : (mask % 2 == 0) = true := by simpa [Nat.and_one_is_mod] using hbit
        rw [ite_eq_left hbit_mod]
        have hpw_sub : pw &&& guardMask 54 10 (n * M) = 0 := by
          apply Nat.eq_of_testBit_eq; intro j
          have hb : (pw &&& guardMask 54 10 ((n + 1) * M)).testBit j = false := by rw [hpw_gm]; simp
          rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb ⊢
          rw [Nat.zero_testBit]
          by_cases hlt : j / 64 < n * M
          · have hlt2 : j / 64 < (n + 1) * M := by rw [Nat.succ_mul]; omega
            simp only [show 54 + 10 = 64 from rfl, hlt, hlt2, decide_true, Bool.true_and] at hb ⊢
            exact hb
          · simp [show 54 + 10 = 64 from rfl, hlt]
        have hlanes_sub : ∀ m < M, lane 64 m sw0 + n * 2 ^ 54 < 2 ^ 64 := by
          intro m hm
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 54) (Nat.le_succ n)) _)
            (hsw0_lanes m hm)
        have hmk : mask >>> 1 = mask / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        rw [hmk] at h
        obtain ⟨hsw1_lt, hsw_le, hlane_le, hws, hob_le, hrec⟩ := ih hsw0_lt hlanes_sub hpw_sub h
        refine ⟨hsw1_lt, hsw_le, hlane_le, hws, hob_le, ?_⟩
        intro obt0 ibt0 swBase hobt hibt hsb_lt hsb_lanes
        obtain ⟨obt1, ibt1, ho1, hi1, hacc, hencO, hencI, hleO, hleI⟩ :=
          hrec obt0 ibt0 swBase hobt hibt hsb_lt hsb_lanes
        refine ⟨obt1, ibt1, ho1, hi1, ?_, hencO, hencI, hleO, hleI⟩
        unfold accumBlockFlow
        rw [ite_eq_left hbit]
        have huv : uv >>> 16 = uv / 65536 := by rw [Nat.shiftRight_eq_div_pow]
        rw [huv, hmk]
        exact hacc
      · have hbit_mod : (mask % 2 == 0) = false := by
          by_cases h0 : mask % 2 = 0
          · exfalso; apply hbit; simpa [Nat.and_one_is_mod] using h0
          · exact beq_false_of_ne h0
        rw [hbit_mod, ite_eq_right (by decide)]
        have hpow : 1 <<< (64 * M) = 2 ^ (64 * M) := by simp [Nat.shiftLeft_eq]
        set w := pw % (1 <<< (64 * M))
        have hw_lt : w < 2 ^ (64 * M) := by rw [← hpow]; exact Nat.mod_lt pw (by rw [hpow]; exact Nat.two_pow_pos _)
        have hw_gm : w &&& guardMask 54 10 M = 0 := by
          change (pw % (1 <<< (64 * M))) &&& guardMask 54 10 M = 0
          rw [hpow]; exact guardMask_slice_mod' hpw_gm
        have hdiv_gm : (pw / (1 <<< (64 * M))) &&& guardMask 54 10 (n * M) = 0 := by
          rw [hpow]; exact guardMask_slice_div' hpw_gm
        have hw_lanes : ∀ m < M, lane 64 m w < 2 ^ 54 :=
          fun m hm => lane_lt_of_guardMask hw_gm hm
        have hno_carry : ∀ m < M, lane 64 m sw0 + lane 64 m w < 2 ^ 64 := by
          intro m hm
          have h1 := hsw0_lanes m hm
          have h2 := hw_lanes m hm
          rw [Nat.succ_mul] at h1
          omega
        obtain ⟨hsw'_lt, hsw'_lanes_eq⟩ := lane_add_no_carry hsw0_lt hw_lt hno_carry
        have hsw'_lanes_bound : ∀ m < M, lane 64 m (sw0 + w) + n * 2 ^ 54 < 2 ^ 64 := by
          intro m hm
          rw [hsw'_lanes_eq m hm]
          have h1 := hsw0_lanes m hm
          have h2 := hw_lanes m hm
          rw [Nat.succ_mul] at h1
          omega
        have hmk : mask >>> 1 = mask / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        rw [hmk] at h
        obtain ⟨hsw1_lt, hsw'_le, hlane_le', hws_rest, ⟨hob'_le, hib'_le⟩, hrec⟩ :=
          ih hsw'_lt hsw'_lanes_bound hdiv_gm h
        refine ⟨hsw1_lt, by omega, ?_, ?_, ⟨le_trans (Nat.le_add_right _ _) hob'_le, le_trans (Nat.le_add_right _ _) hib'_le⟩, ?_⟩
        · intro m hm; have h1 := hlane_le' m hm; rw [hsw'_lanes_eq m hm] at h1; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨by rw [hpow]; exact hw_lt, beq_iff_eq.mpr hw_gm⟩
          · exact hws_rest x hmem
        · intro obt0 ibt0 swBase hobt hibt hsb_lt hsb_lanes
          have hno_carry_base : ∀ m < M, lane 64 m swBase + lane 64 m w < 2 ^ 64 := by
            intro m hm
            have h1 := hsb_lanes m hm
            have h2 := hlane_le' m hm
            rw [hsw'_lanes_eq m hm] at h2
            omega
          obtain ⟨hsb'_lt, hsb'_lanes_eq⟩ := lane_add_no_carry hsb_lt hw_lt hno_carry_base
          have hsb'_lanes : ∀ m < M, lane 64 m (swBase + w) + (lane 64 m sw1 - lane 64 m (sw0 + w)) < 2 ^ 54 := by
            intro m hm
            rw [hsb'_lanes_eq m hm, hsw'_lanes_eq m hm]
            have h1 := hsb_lanes m hm
            have h2 := hlane_le' m hm
            rw [hsw'_lanes_eq m hm] at h2
            omega
          have hloU_lt : uv % 65536 % 256 < 256 := Nat.mod_lt _ (by omega)
          have hloV_lt : uv % 65536 / 256 < 256 := by have := Nat.mod_lt uv (by omega : 0 < 65536); omega
          have hloU_eq : uv &&& 0xFF = uv % 65536 % 256 := by
            change uv &&& (2 ^ 8 - 1) = uv % 65536 % 256
            rw [Nat.and_two_pow_sub_one_eq_mod]
            omega
          have hloV_eq : (uv >>> 8) &&& 0xFF = uv % 65536 / 256 := by
            rw [Nat.shiftRight_eq_div_pow]
            change (uv / 2 ^ 8) &&& (2 ^ 8 - 1) = uv % 65536 / 256
            rw [Nat.and_two_pow_sub_one_eq_mod]
            omega
          set loU := uv % 65536 % 256
          set loV := uv % 65536 / 256
          obtain ⟨obt1, ibt1, ho1, hi1, hacc, hencO, hencI, hleO, hleI⟩ :=
            hrec (obt0.addAt 8 loU w) (ibt0.addAt 8 loV w) (swBase + w)
              (btreeAddAt_wf hobt loU w) (btreeAddAt_wf hibt loV w) hsb'_lt hsb'_lanes
          refine ⟨obt1, ibt1, ho1, hi1, ?_, ?_, ?_, ?_, ?_⟩
          · unfold accumBlockFlow
            rw [ite_eq_right hbit]
            dsimp only
            have hsb'_gm : (swBase + w) &&& guardMask 54 10 M = 0 := by
              apply guardMask_of_lanes'
              intro m hm
              rw [hsb'_lanes_eq m hm]
              have h1 := hsb_lanes m hm
              have h2 := hlane_le' m hm
              rw [hsw'_lanes_eq m hm] at h2
              omega
            rw [ite_eq_left (beq_iff_eq.mpr hsb'_gm)]
            have huv : uv >>> 16 = uv / 65536 := by rw [Nat.shiftRight_eq_div_pow]
            rw [huv, hmk, hloU_eq, hloV_eq]
            have hsw_eq : swBase + w + (sw1 - (sw0 + w)) = swBase + (sw1 - sw0) := by omega
            rw [← hsw_eq]
            exact hacc
          · rw [hencO, encodeBTree_addAt hobt loU w hloU_lt]
            have hsh : w <<< (loU * (64 * M)) = w * 2 ^ (loU * (64 * M)) := by rw [Nat.shiftLeft_eq]
            rw [hsh] at hob'_le
            omega
          · rw [hencI, encodeBTree_addAt hibt loV w hloV_lt]
            have hsh : w <<< (loV * (64 * M)) = w * 2 ^ (loV * (64 * M)) := by rw [Nat.shiftLeft_eq]
            rw [hsh] at hib'_le
            omega
          · intro lo hlo
            have h1 := hleO lo hlo
            rw [btreeAddAt_get hobt loU lo w hloU_lt hlo] at h1
            split_ifs at h1 <;> omega
          · intro lo hlo
            have h1 := hleI lo hlo
            rw [btreeAddAt_get hibt loV lo w hloV_lt hlo] at h1
            split_ifs at h1 <;> omega

/-- Composable soundness certificate for a slice `rs` of `masterRawAll`. -/
def BigBlockOK (M : ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (ot4 it4 : T4 ℕ) (sw : ℕ) : Prop :=
  ot4.wf 4 ∧ it4.wf 4 ∧
  sw < 2 ^ (64 * M) ∧ sw &&& guardMask 54 10 M = 0 ∧
  ∃ fs, checkFlowWeightsBound M fs = true ∧
    ∀ (ot0 it0 : BTree (BTree ℕ)) (sw0 : ℕ),
      btreeWfOuter 8 ot0 → btreeWfOuter 8 it0 →
      sw0 < 2 ^ (64 * M) →
      (∀ m < M, lane 64 m sw0 + lane 64 m sw < 2 ^ 54) →
      ∃ ot1 it1,
        btreeWfOuter 8 ot1 ∧ btreeWfOuter 8 it1 ∧
        accumMasterFlow (guardMask 54 10 M) rs fs ot0 it0 sw0 = some (ot1, it1, sw0 + sw) ∧
        (∀ b < 256, encodeBTree (64 * M) 8 (ot1.get 8 b) =
          encodeBTree (64 * M) 8 (ot0.get 8 b) + ot4.get 4 b) ∧
        (∀ b < 256, encodeBTree (64 * M) 8 (it1.get 8 b) =
          encodeBTree (64 * M) 8 (it0.get 8 b) + it4.get 4 b) ∧
        (∀ b < 256, ∀ lo < 256, (ot1.get 8 b).get 8 lo ≤ (ot0.get 8 b).get 8 lo + sw) ∧
        (∀ b < 256, ∀ lo < 256, (it1.get 8 b).get 8 lo ≤ (it0.get 8 b).get 8 lo + sw)

private theorem accumMasterBigFlow_sound (M : ℕ)
    {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {fs : List (ℕ × ℕ)}
    {ot0 it0 ot1 it1 : T4 ℕ} {sw0 sw1 : ℕ}
    (hot0 : ot0.wf 4) (hit0 : it0.wf 4)
    (hsw0_lt : sw0 < 2 ^ (64 * M))
    (hsw0_gm : sw0 &&& guardMask 54 10 M = 0)
    (h : accumMasterBigFlow (1 <<< (64 * M)) (64 * M) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      rs fs ot0 it0 sw0 = some (ot1, it1, sw1)) :
    ot1.wf 4 ∧ it1.wf 4 ∧
    sw1 < 2 ^ (64 * M) ∧ sw1 &&& guardMask 54 10 M = 0 ∧
    sw0 ≤ sw1 ∧
    (∀ m < M, lane 64 m sw0 ≤ lane 64 m sw1) ∧
    (∀ b < 256, ot0.get 4 b ≤ ot1.get 4 b ∧ it0.get 4 b ≤ it1.get 4 b) ∧
    checkFlowWeightsBound M (unpackFlowList (1 <<< (64 * M)) rs fs) = true ∧
    (∀ (obt0 ibt0 : BTree (BTree ℕ)) (swBase : ℕ),
      btreeWfOuter 8 obt0 → btreeWfOuter 8 ibt0 →
      swBase < 2 ^ (64 * M) →
      (∀ m < M, lane 64 m swBase + (lane 64 m sw1 - lane 64 m sw0) < 2 ^ 54) →
      ∃ obt1 ibt1,
        btreeWfOuter 8 obt1 ∧ btreeWfOuter 8 ibt1 ∧
        accumMasterFlow (guardMask 54 10 M) rs
          (unpackFlowList (1 <<< (64 * M)) rs fs) obt0 ibt0 swBase =
          some (obt1, ibt1, swBase + (sw1 - sw0)) ∧
        (∀ b < 256, encodeBTree (64 * M) 8 (obt1.get 8 b) =
          encodeBTree (64 * M) 8 (obt0.get 8 b) + (ot1.get 4 b - ot0.get 4 b)) ∧
        (∀ b < 256, encodeBTree (64 * M) 8 (ibt1.get 8 b) =
          encodeBTree (64 * M) 8 (ibt0.get 8 b) + (it1.get 4 b - it0.get 4 b)) ∧
        (∀ b < 256, ∀ lo < 256, (obt1.get 8 b).get 8 lo ≤ (obt0.get 8 b).get 8 lo + (sw1 - sw0)) ∧
        (∀ b < 256, ∀ lo < 256, (ibt1.get 8 b).get 8 lo ≤ (ibt0.get 8 b).get 8 lo + (sw1 - sw0))) := by
  induction rs generalizing fs ot0 it0 sw0 with
  | nil =>
    cases fs with
    | nil =>
      unfold accumMasterBigFlow at h
      injection h with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
      refine ⟨hot0, hit0, hsw0_lt, hsw0_gm, le_refl _, fun _ _ => le_refl _,
        fun _ _ => ⟨le_refl _, le_refl _⟩, by simp [unpackFlowList, checkFlowWeightsBound], ?_⟩
      intro obt0 ibt0 swBase ho hi _ _
      refine ⟨obt0, ibt0, ho, hi, ?_, fun _ _ => by simp, fun _ _ => by simp,
        fun _ _ _ _ => by omega, fun _ _ _ _ => by omega⟩
      simp [accumMasterFlow, unpackFlowList]
    | cons _ _ => cases h
  | cons r rs ih =>
    cases fs with
    | nil => cases h
    | cons fl fs =>
      rcases r with ⟨bU, bV, n, uv, perm⟩
      rcases fl with ⟨mask, pw⟩
      unfold accumMasterBigFlow at h
      unfold unpackFlowList
      split_ifs at h with hskip hpre
      · rw [ite_eq_left hskip]
        obtain ⟨ho1, hi1, hsw1_lt, hsw1_gm, hsw_le, hlane_le, hget_le, hfw, hrec⟩ :=
          ih hot0 hit0 hsw0_lt hsw0_gm h
        refine ⟨ho1, hi1, hsw1_lt, hsw1_gm, hsw_le, hlane_le, hget_le, ?_, ?_⟩
        · unfold checkFlowWeightsBound at hfw ⊢; simp [hfw]
        · intro obt0 ibt0 swBase ho hi hsb_lt hsb_lanes
          obtain ⟨obt1, ibt1, hob1, hib1, hacc, hencO, hencI, hleO, hleI⟩ :=
            hrec obt0 ibt0 swBase ho hi hsb_lt hsb_lanes
          refine ⟨obt1, ibt1, hob1, hib1, ?_, hencO, hencI, hleO, hleI⟩
          unfold accumMasterFlow; simp [hacc]
      · rw [ite_eq_right hskip]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
        obtain ⟨⟨⟨hbU, hbV⟩, hn64⟩, hpw64⟩ := hpre
        cases hblk : accumBigBlock (1 <<< (64 * M)) (64 * M) n uv mask pw 0 0 sw0 with
        | none => rw [hblk] at h; cases h
        | some triple =>
          rcases triple with ⟨dob, dib, sw'⟩
          rw [hblk] at h; dsimp only at h
          split_ifs at h with hsw'_gm_b
          have hsw'_gm : sw' &&& guardMask 54 10 M = 0 := beq_iff_eq.mp hsw'_gm_b
          have hsw0_lanes : ∀ m < M, lane 64 m sw0 + n * 2 ^ 54 < 2 ^ 64 := by
            intro m hm
            have hlt : lane 64 m sw0 < 2 ^ 54 := lane_lt_of_guardMask hsw0_gm hm
            have h65 : 65 * 2 ^ 54 < 2 ^ 64 := by norm_num
            have : n * 2 ^ 54 ≤ 64 * 2 ^ 54 := Nat.mul_le_mul_right _ hn64
            omega
          have hpw_n : pw &&& guardMask 54 10 (n * M) = 0 := by
            apply Nat.eq_of_testBit_eq; intro j
            have hb : (pw &&& guardMask 54 10 (64 * M)).testBit j = false := by rw [hpw64]; simp
            rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb ⊢
            rw [Nat.zero_testBit]
            by_cases hlt : j / 64 < n * M
            · have hlt64 : j / 64 < 64 * M := lt_of_lt_of_le hlt (Nat.mul_le_mul_right M hn64)
              simp only [show 54 + 10 = 64 from rfl, hlt, hlt64, decide_true, Bool.true_and] at hb ⊢
              exact hb
            · simp [show 54 + 10 = 64 from rfl, hlt]
          obtain ⟨hsw'_lt, hsw0_le', hlane_le0, hblk_w, _, hblk_rec⟩ :=
            accumBigBlock_sound M hsw0_lt hsw0_lanes hpw_n hblk
          have hot'_wf := T4.addAt_wf hot0 bU dob
          have hit'_wf := T4.addAt_wf hit0 bV dib
          obtain ⟨ho1, hi1, hsw1_lt, hsw1_gm, hsw'_le1, hlane_le1, hget_le1, hfw, hrec⟩ :=
            ih hot'_wf hit'_wf hsw'_lt hsw'_gm h
          refine ⟨ho1, hi1, hsw1_lt, hsw1_gm, by omega,
            fun m hm => le_trans (hlane_le0 m hm) (hlane_le1 m hm), ?_, ?_, ?_⟩
          · intro b hb
            have h1 := hget_le1 b hb
            rw [T4.addAt_get hot0 bU b dob hbU hb, T4.addAt_get hit0 bV b dib hbV hb] at h1
            constructor <;> (split_ifs at h1 <;> omega)
          · unfold checkFlowWeightsBound at hfw ⊢
            simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hfw ⊢
            refine ⟨fun w hw => ?_, hfw⟩
            obtain ⟨hlt, hgm⟩ := hblk_w w hw
            simp [hlt, hgm]
          · intro obt0 ibt0 swBase ho hi hsb_lt hsb_lanes
            have hsb_lanes0 : ∀ m < M, lane 64 m swBase + (lane 64 m sw' - lane 64 m sw0) < 2 ^ 54 := by
              intro m hm
              have h1 := hsb_lanes m hm
              have h2 := hlane_le0 m hm
              have h3 := hlane_le1 m hm
              omega
            obtain ⟨obM, ibM, hobM, hibM, hblk_acc, hencObM, hencIbM, hleObM, hleIbM⟩ :=
              hblk_rec (obt0.get 8 bU) (ibt0.get 8 bV) swBase
                (btreeWfOuter_get ho bU) (btreeWfOuter_get hi bV) hsb_lt hsb_lanes0
            have hdiff_lt : sw' - sw0 < 2 ^ (64 * M) := by omega
            have hdiff_lanes : ∀ m < M, lane 64 m (sw' - sw0) = lane 64 m sw' - lane 64 m sw0 :=
              lane_sub_no_borrow hsw0_le' hlane_le0
            have hno_carry_b : ∀ m < M, lane 64 m swBase + lane 64 m (sw' - sw0) < 2 ^ 64 := by
              intro m hm
              rw [hdiff_lanes m hm]
              have := hsb_lanes0 m hm
              omega
            obtain ⟨hsb'_lt, hsb'_lanes_eq⟩ := lane_add_no_carry hsb_lt hdiff_lt hno_carry_b
            have hsb'_lanes : ∀ m < M, lane 64 m (swBase + (sw' - sw0)) + (lane 64 m sw1 - lane 64 m sw') < 2 ^ 54 := by
              intro m hm
              rw [hsb'_lanes_eq m hm, hdiff_lanes m hm]
              have h1 := hsb_lanes m hm
              have h2 := hlane_le0 m hm
              have h3 := hlane_le1 m hm
              omega
            set obtM := btreeModify 8 obt0 bU (fun _ => obM)
            set ibtM := btreeModify 8 ibt0 bV (fun _ => ibM)
            have hobtM_wf : btreeWfOuter 8 obtM := btreeModify_wfOuter ho bU _ (fun _ _ => hobM)
            have hibtM_wf : btreeWfOuter 8 ibtM := btreeModify_wfOuter hi bV _ (fun _ _ => hibM)
            obtain ⟨obt1, ibt1, hob1, hib1, hrec_acc, hencO1, hencI1, hleO1, hleI1⟩ :=
              hrec obtM ibtM (swBase + (sw' - sw0)) hobtM_wf hibtM_wf hsb'_lt hsb'_lanes
            have hsw_comb : swBase + (sw' - sw0) + (sw1 - sw') = swBase + (sw1 - sw0) := by omega
            rw [hsw_comb] at hrec_acc
            refine ⟨obt1, ibt1, hob1, hib1, ?_, ?_, ?_, ?_, ?_⟩
            · unfold accumMasterFlow
              by_cases hzero : (mask == 0 && (unpackFlowBlock (1 <<< (64 * M)) n mask pw).isEmpty) = true
              · rw [ite_eq_left hzero]
                simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hzero
                rw [hzero.2, hzero.1] at hblk_acc
                rw [accumBlockFlow_mask_zero'] at hblk_acc
                simp only [Option.some.injEq, Prod.mk.injEq] at hblk_acc
                rcases hblk_acc with ⟨h1, h2, h3⟩
                have hmod_id : ∀ d (t : BTree (BTree ℕ)) i, btreeModify d t i (fun _ => t.get d i) = t := by
                  intro d; induction d with
                  | zero => intro t i; cases t <;> rfl
                  | succ d ihd =>
                    intro t i; cases t with
                    | leaf _ => rfl
                    | node l r => unfold btreeModify BTree.get; split_ifs <;> simp [ihd]
                have hot_eq : obtM = obt0 := by dsimp [obtM]; rw [← h1]; exact hmod_id 8 obt0 bU
                have hit_eq : ibtM = ibt0 := by dsimp [ibtM]; rw [← h2]; exact hmod_id 8 ibt0 bV
                rw [hot_eq, hit_eq, ← h3] at hrec_acc
                exact hrec_acc
              · rw [ite_eq_right hzero]
                dsimp only
                rw [hblk_acc]
                exact hrec_acc
            · intro b hb
              rw [hencO1 b hb]
              have hgetM : obtM.get 8 b = if b = bU then obM else obt0.get 8 b :=
                btreeModify_get_outer ho bU b _ hbU hb
              have hget4 : (ot0.addAt 4 bU dob).get 4 b = ot0.get 4 b + if b = bU then dob else 0 :=
                T4.addAt_get hot0 bU b dob hbU hb
              have hle4 := (hget_le1 b hb).1
              rw [hget4] at hle4 ⊢
              rw [hgetM]
              split_ifs with heq
              · subst heq; rw [hencObM]; simp only [↓reduceIte, Nat.sub_zero] at hle4 ⊢; omega
              · simp only [heq, ↓reduceIte, Nat.add_zero] at hle4 ⊢
            · intro b hb
              rw [hencI1 b hb]
              have hgetM : ibtM.get 8 b = if b = bV then ibM else ibt0.get 8 b :=
                btreeModify_get_outer hi bV b _ hbV hb
              have hget4 : (it0.addAt 4 bV dib).get 4 b = it0.get 4 b + if b = bV then dib else 0 :=
                T4.addAt_get hit0 bV b dib hbV hb
              have hle4 := (hget_le1 b hb).2
              rw [hget4] at hle4 ⊢
              rw [hgetM]
              split_ifs with heq
              · subst heq; rw [hencIbM]; simp only [↓reduceIte, Nat.sub_zero] at hle4 ⊢; omega
              · simp only [heq, ↓reduceIte, Nat.add_zero] at hle4 ⊢
            · intro b hb lo hlo
              have h1 := hleO1 b hb lo hlo
              have hgetM : obtM.get 8 b = if b = bU then obM else obt0.get 8 b :=
                btreeModify_get_outer ho bU b _ hbU hb
              rw [hgetM] at h1
              split_ifs at h1 with heq
              · subst heq; have h2 := hleObM lo hlo; omega
              · omega
            · intro b hb lo hlo
              have h1 := hleI1 b hb lo hlo
              have hgetM : ibtM.get 8 b = if b = bV then ibM else ibt0.get 8 b :=
                btreeModify_get_outer hi bV b _ hbV hb
              rw [hgetM] at h1
              split_ifs at h1 with heq
              · subst heq; have h2 := hleIbM lo hlo; omega
              · omega

/-- Build a `BigBlockOK` certificate from `checkBigBlockPart ... = true`. -/
theorem bigBlockOK_of_check {M : ℕ}
    {masterPart : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {flowPacked : List (ℕ × ℕ)}
    {otOut itOut : T4 ℕ} {swOut : ℕ}
    (h : checkBigBlockPart M masterPart flowPacked otOut itOut swOut = true) :
    BigBlockOK M masterPart otOut itOut swOut := by
  unfold checkBigBlockPart at h
  dsimp only at h
  cases hres : accumMasterBigFlow (1 <<< (64 * M)) (64 * M) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      masterPart flowPacked (zeroT4 4) (zeroT4 4) 0 with
  | none => rw [hres] at h; cases h
  | some triple =>
    rcases triple with ⟨ot', it', sw'⟩
    rw [hres] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hsw_eq, hot_eq⟩, hit_eq⟩ := h
    subst hsw_eq
    have hot := T4.eqNat_eq hot_eq
    have hit := T4.eqNat_eq hit_eq
    subst hot; subst hit
    have h0_lt : (0 : ℕ) < 2 ^ (64 * M) := Nat.two_pow_pos _
    have h0_gm : (0 : ℕ) &&& guardMask 54 10 M = 0 := by simp
    obtain ⟨ho1, hi1, hsw1_lt, hsw1_gm, _, _, _, hfw, hrec⟩ :=
      accumMasterBigFlow_sound M (zeroT4_wf 4) (zeroT4_wf 4) h0_lt h0_gm hres
    refine ⟨ho1, hi1, hsw1_lt, hsw1_gm, unpackFlowList (1 <<< (64 * M)) masterPart flowPacked, hfw, ?_⟩
    intro obt0 ibt0 swBase ho hi hsb_lt hsb_lanes
    have h0_lane : ∀ m, lane 64 m 0 = 0 := fun m => by simp [lane]
    have hsb_lanes' : ∀ m < M, lane 64 m swBase + (lane 64 m sw' - lane 64 m 0) < 2 ^ 54 := by
      intro m hm; rw [h0_lane m, Nat.sub_zero]; exact hsb_lanes m hm
    obtain ⟨obt1, ibt1, hob1, hib1, hacc, hencO, hencI, hleO, hleI⟩ :=
      hrec obt0 ibt0 swBase ho hi hsb_lt hsb_lanes'
    refine ⟨obt1, ibt1, hob1, hib1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hacc
    · intro b hb; simpa [zeroT4_get] using hencO b hb
    · intro b hb; simpa [zeroT4_get] using hencI b hb
    · intro b hb lo hlo; simpa using hleO b hb lo hlo
    · intro b hb lo hlo; simpa using hleI b hb lo hlo

/-- Combine two adjacent `BigBlockOK` certificates when their combined `sw` has no guard bits set. -/
theorem BigBlockOK.append {M : ℕ}
    {rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    {ot1 it1 ot2 it2 : T4 ℕ} {sw1 sw2 : ℕ}
    (h1 : BigBlockOK M rs1 ot1 it1 sw1)
    (h2 : BigBlockOK M rs2 ot2 it2 sw2)
    (hgm : (sw1 + sw2) &&& guardMask 54 10 M = 0) :
    BigBlockOK M (rs1 ++ rs2) (ot1.add 4 ot2) (it1.add 4 it2) (sw1 + sw2) := by
  rcases h1 with ⟨ho1, hi1, hsw1_lt, hsw1_gm, fs1, hfw1, hrec1⟩
  rcases h2 with ⟨ho2, hi2, hsw2_lt, hsw2_gm, fs2, hfw2, hrec2⟩
  have hnc : ∀ m < M, lane 64 m sw1 + lane 64 m sw2 < 2 ^ 64 := by
    intro m hm
    have a : lane 64 m sw1 < 2 ^ 54 := lane_lt_of_guardMask hsw1_gm hm
    have b : lane 64 m sw2 < 2 ^ 54 := lane_lt_of_guardMask hsw2_gm hm
    omega
  obtain ⟨hsw12_lt, hsw12_lanes⟩ := lane_add_no_carry hsw1_lt hsw2_lt hnc
  refine ⟨T4.add_wf ho1 ho2, T4.add_wf hi1 hi2, hsw12_lt, hgm,
    fs1 ++ fs2, checkFlowWeightsBound_append hfw1 hfw2, ?_⟩
  intro obt0 ibt0 sw0 ho0 hi0 hsw0_lt hsw0_lanes
  have hsw0_lanes1 : ∀ m < M, lane 64 m sw0 + lane 64 m sw1 < 2 ^ 54 := by
    intro m hm; have := hsw0_lanes m hm; rw [hsw12_lanes m hm] at this; omega
  obtain ⟨obtM, ibtM, hoM, hiM, hacc1, hencO1, hencI1, hleO1, hleI1⟩ :=
    hrec1 obt0 ibt0 sw0 ho0 hi0 hsw0_lt hsw0_lanes1
  have hnc01 : ∀ m < M, lane 64 m sw0 + lane 64 m sw1 < 2 ^ 64 := by
    intro m hm; have := hsw0_lanes1 m hm; omega
  obtain ⟨hsw01_lt, hsw01_lanes⟩ := lane_add_no_carry hsw0_lt hsw1_lt hnc01
  have hsw01_lanes2 : ∀ m < M, lane 64 m (sw0 + sw1) + lane 64 m sw2 < 2 ^ 54 := by
    intro m hm; rw [hsw01_lanes m hm]; have := hsw0_lanes m hm; rw [hsw12_lanes m hm] at this; omega
  obtain ⟨obt2, ibt2, ho2', hi2', hacc2, hencO2, hencI2, hleO2, hleI2⟩ :=
    hrec2 obtM ibtM (sw0 + sw1) hoM hiM hsw01_lt hsw01_lanes2
  refine ⟨obt2, ibt2, ho2', hi2', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.add_assoc]; exact accumMasterFlow_append hacc1 hacc2
  · intro b hb; rw [hencO2 b hb, hencO1 b hb, T4.add_get ho1 ho2 b, Nat.add_assoc]
  · intro b hb; rw [hencI2 b hb, hencI1 b hb, T4.add_get hi1 hi2 b, Nat.add_assoc]
  · intro b hb lo hlo
    have a := hleO2 b hb lo hlo; have c := hleO1 b hb lo hlo; omega
  · intro b hb lo hlo
    have a := hleI2 b hb lo hlo; have c := hleI1 b hb lo hlo; omega

private theorem checkBucketBigRec_sound {M strideW d lo : ℕ}
    {spB smB : BTree ℕ} {skipZero : Bool} {ob ib : ℕ}
    (hob : ob < 2 ^ (2 ^ d * strideW)) (hib : ib < 2 ^ (2 ^ d * strideW))
    (h : checkBucketBigRec M strideW spB smB skipZero d lo ob ib = true)
    (k : ℕ) (hk : k < 2 ^ d) (hne : skipZero = false ∨ lo + k ≠ 0) :
    swarLe 64 M
      (spB.get 8 (lo + k) + (ib / 2 ^ (k * strideW)) % 2 ^ strideW)
      (smB.get 8 (lo + k) + (ob / 2 ^ (k * strideW)) % 2 ^ strideW) = true := by
  induction d generalizing skipZero lo ob ib k with
  | zero =>
    unfold checkBucketBigRec at h
    have hk0 : k = 0 := by omega
    subst hk0
    have hsk : (skipZero && (lo == 0)) = false := by
      rcases hne with h1 | h2
      · simp [h1]
      · have : lo ≠ 0 := by omega
        simp [beq_false_of_ne this]
    rw [hsk, ite_eq_right (by decide)] at h
    simp only [Nat.pow_zero, Nat.one_mul] at hob hib
    simpa [Nat.mod_eq_of_lt hob, Nat.mod_eq_of_lt hib] using h
  | succ d ih =>
    unfold checkBucketBigRec at h
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    have hshd : (1 <<< d) = 2 ^ d := by simp [Nat.shiftLeft_eq]
    split_ifs at h with hzero
    · simp only [Bool.and_eq_true, beq_iff_eq] at h hzero
      rcases hzero with ⟨rfl, rfl⟩
      have h0lt : 0 < 2 ^ (2 ^ d * strideW) := Nat.two_pow_pos _
      by_cases hlt : k < 2 ^ d
      · have := ih h0lt h0lt h.1 k hlt hne
        simpa using this
      · have hge : 2 ^ d ≤ k := by omega
        have hk' : k - 2 ^ d < 2 ^ d := by omega
        have h1 := ih h0lt h0lt h.2 (k - 2 ^ d) hk' (Or.inl rfl)
        rw [hshd] at h1
        have hlo_eq : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        rw [hlo_eq] at h1
        simpa using h1
    · dsimp only at h
      simp only [Bool.and_eq_true] at h
      have hpow_half : 1 <<< ((1 <<< d) * strideW) = 2 ^ (2 ^ d * strideW) := by
        simp [Nat.shiftLeft_eq]
      have hdiv_lt : ∀ x, x < 2 ^ (2 ^ (d + 1) * strideW) → x >>> ((1 <<< d) * strideW) < 2 ^ (2 ^ d * strideW) := by
        intro x hx
        rw [Nat.shiftRight_eq_div_pow, hshd]
        have hmul : 2 ^ (2 ^ (d + 1) * strideW) = 2 ^ (2 ^ d * strideW) * 2 ^ (2 ^ d * strideW) := by
          rw [← Nat.pow_add, ← Nat.add_mul, hpow2]
        rw [hmul] at hx
        exact Nat.div_lt_of_lt_mul hx
      have hmod_lt : ∀ x, x % (1 <<< ((1 <<< d) * strideW)) < 2 ^ (2 ^ d * strideW) := by
        intro x; rw [hpow_half]; exact Nat.mod_lt x (Nat.two_pow_pos _)
      by_cases hlt : k < 2 ^ d
      · have h1 := ih (hmod_lt ob) (hmod_lt ib) h.1 k hlt hne
        rw [hpow_half] at h1
        have hslice : ∀ x, ((x % 2 ^ (2 ^ d * strideW)) / 2 ^ (k * strideW)) % 2 ^ strideW =
            (x / 2 ^ (k * strideW)) % 2 ^ strideW := by
          intro x
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
            Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
          by_cases hj : j < strideW
          · have hlt2 : j + k * strideW < 2 ^ d * strideW := by
              have : (k + 1) * strideW ≤ 2 ^ d * strideW := Nat.mul_le_mul_right strideW hlt
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            simp [hj, hlt2]
          · simp [hj]
        rw [hslice ib, hslice ob] at h1
        exact h1
      · have hge : 2 ^ d ≤ k := by omega
        have hk' : k - 2 ^ d < 2 ^ d := by omega
        have h1 := ih (hdiv_lt ob hob) (hdiv_lt ib hib) h.2 (k - 2 ^ d) hk' (Or.inl rfl)
        rw [hshd] at h1
        have hlo_eq : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        rw [hlo_eq] at h1
        have hslice : ∀ x, ((x >>> (2 ^ d * strideW)) / 2 ^ ((k - 2 ^ d) * strideW)) % 2 ^ strideW =
            (x / 2 ^ (k * strideW)) % 2 ^ strideW := by
          intro x
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.add_mul,
            Nat.add_sub_cancel' hge]
        rw [hslice ib, hslice ob] at h1
        exact h1

/-- Final soundness bridge: given `BigBlockOK` on `masterRawAll` and `checkFinalBig = true`,
conclude `∃ flowRaw, checkDirectFlow M spT smT masterRawAll flowRaw = true`. -/
theorem checkDirectFlow_of_BigBlockOK {M : ℕ} {spT smT : BTree (BTree ℕ)}
    {masterRaw : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {ot4 it4 : T4 ℕ} {sw : ℕ}
    (hblk : BigBlockOK M masterRaw ot4 it4 sw)
    (hfin : checkFinalBig M spT smT ot4 it4 sw = true) :
    ∃ flowRaw, checkDirectFlow M spT smT masterRaw flowRaw = true := by
  unfold checkFinalBig at hfin
  dsimp only at hfin
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfin
  obtain ⟨⟨⟨⟨⟨hM_pos, hsw_lt⟩, hsw_gm⟩, hsp⟩, hsm⟩, hbal⟩ := hfin
  have hsw_lt' : sw < 2 ^ (64 * M) := by simpa [Nat.shiftLeft_eq] using hsw_lt
  have hleaf : ∀ d (t : BTree ℕ),
      checkLeafDemandsTree (guardMask 54 10 M) (1 <<< (64 * M)) d t = true →
      ∀ i, ((t.get d i < 1 <<< (64 * M)) && (t.get d i &&& guardMask 54 10 M == 0)) = true := by
    intro d; induction d with
    | zero =>
      intro t ht i; cases t with
      | leaf x =>
        unfold checkLeafDemandsTree at ht
        simp only [BTree.get]
        by_cases hx : x == 0
        · rw [beq_iff_eq] at hx; subst hx
          have hpos : 0 < 1 <<< (64 * M) := by simp [Nat.shiftLeft_eq]
          simp [hpos]
        · simp only [hx] at ht; exact ht
      | node _ _ => cases ht
    | succ d ih =>
      intro t ht i; cases t with
      | leaf _ => cases ht
      | node l r =>
        unfold checkLeafDemandsTree at ht; simp only [Bool.and_eq_true] at ht
        unfold BTree.get; split_ifs
        · exact ih l ht.1 _
        · exact ih r ht.2 _
  have houter : ∀ d (t : BTree (BTree ℕ)),
      checkOuterDemandsTree (guardMask 54 10 M) (1 <<< (64 * M)) d t = true →
      ∀ b lo, (((t.get d b).get 8 lo < 1 <<< (64 * M)) &&
        ((t.get d b).get 8 lo &&& guardMask 54 10 M == 0)) = true := by
    intro d; induction d with
    | zero =>
      intro t ht b lo; cases t with
      | leaf tb => exact hleaf 8 tb ht lo
      | node _ _ => cases ht
    | succ d ih =>
      intro t ht b lo; cases t with
      | leaf _ => cases ht
      | node l r =>
        unfold checkOuterDemandsTree at ht; simp only [Bool.and_eq_true] at ht
        have hget : (BTree.node l r).get (d + 1) b =
            if b &&& 1 == 0 then l.get d (b >>> 1) else r.get d (b >>> 1) := rfl
        rw [hget]; split_ifs
        · exact ih l ht.1 _ lo
        · exact ih r ht.2 _ lo
  have hsp' := houter 8 spT hsp
  have hsm' := houter 8 smT hsm
  have hdem : checkAllDemandsBound M spT smT 202 = true := by
    have hall : ∀ n, checkAllDemandsBound M spT smT n = true := by
      intro n; induction n with
      | zero => rfl
      | succ b ihb =>
        unfold checkAllDemandsBound
        simp only [Bool.and_eq_true, ihb, and_true]
        have hbk : ∀ k, checkBucketDemandsBound M (guardMask 54 10 M) (1 <<< (64 * M))
            (spT.get 8 b) (smT.get 8 b) k = true := by
          intro k; induction k with
          | zero => rfl
          | succ lo ihlo =>
            unfold checkBucketDemandsBound
            have h1 := hsp' b lo; have h2 := hsm' b lo
            simp only [Bool.and_eq_true] at h1 h2 ⊢
            exact ⟨⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩, ihlo⟩
        exact hbk 256
    exact hall 202
  rcases hblk with ⟨_, _, _, _, fs, hfw, hrec⟩
  have h0_lt : (0 : ℕ) < 2 ^ (64 * M) := Nat.two_pow_pos _
  have h0_lanes : ∀ m < M, lane 64 m 0 + lane 64 m sw < 2 ^ 54 := by
    intro m hm
    have h0 : lane 64 m 0 = 0 := by simp [lane]
    rw [h0, Nat.zero_add]
    exact lane_lt_of_guardMask hsw_gm hm
  obtain ⟨ot1, it1, ho1, hi1, hacc, hencO, hencI, hleO, hleI⟩ :=
    hrec zeroBucketTree zeroBucketTree 0 zeroBucketTree_wfOuter zeroBucketTree_wfOuter h0_lt h0_lanes
  refine ⟨fs, ?_⟩
  unfold checkDirectFlow
  simp only [Bool.and_eq_true, hdem, hfw, true_and]
  rw [hacc]
  have hstride_pos : 0 < 64 * M := by omega
  have hbal_rec : ∀ n, n ≤ 202 →
      checkAllBucketsBig M (64 * M) spT smT ot4 it4 n = true →
      checkAllBucketsBalance M spT smT ot1 it1 n = true := by
    intro n; induction n with
    | zero => intros; rfl
    | succ b ihb =>
      intro hn hbig
      unfold checkAllBucketsBig at hbig
      simp only [Bool.and_eq_true] at hbig
      unfold checkAllBucketsBalance
      simp only [Bool.and_eq_true, ihb (by omega) hbig.2, and_true]
      have hb256 : b < 256 := by omega
      have hot_enc : encodeBTree (64 * M) 8 (ot1.get 8 b) = ot4.get 4 b := by
        simpa [encodeBTree_zeroBucketTree] using hencO b hb256
      have hit_enc : encodeBTree (64 * M) 8 (it1.get 8 b) = it4.get 4 b := by
        simpa [encodeBTree_zeroBucketTree] using hencI b hb256
      have hot_bnd : ∀ lo < 2 ^ 8, (ot1.get 8 b).get 8 lo < 2 ^ (64 * M) := by
        intro lo hlo
        have h1 := hleO b hb256 lo hlo
        rw [zeroBucketTree_get, Nat.zero_add] at h1
        omega
      have hit_bnd : ∀ lo < 2 ^ 8, (it1.get 8 b).get 8 lo < 2 ^ (64 * M) := by
        intro lo hlo
        have h1 := hleI b hb256 lo hlo
        rw [zeroBucketTree_get, Nat.zero_add] at h1
        omega
      have hot4_lt : ot4.get 4 b < 2 ^ (2 ^ 8 * (64 * M)) := by
        rw [← hot_enc]; exact encodeBTree_lt hstride_pos (btreeWfOuter_get ho1 b) hot_bnd
      have hit4_lt : it4.get 4 b < 2 ^ (2 ^ 8 * (64 * M)) := by
        rw [← hit_enc]; exact encodeBTree_lt hstride_pos (btreeWfOuter_get hi1 b) hit_bnd
      have hbk : ∀ k, k ≤ 256 →
          checkBucketBalance M b (spT.get 8 b) (smT.get 8 b)
            (ot1.get 8 b) (it1.get 8 b) k = true := by
        intro k hk; induction k with
        | zero => rfl
        | succ lo ihlo =>
          unfold checkBucketBalance
          simp only [Bool.and_eq_true, ihlo (by omega), and_true]
          split_ifs with h0
          · rfl
          · have hlo256 : lo < 2 ^ 8 := by omega
            have hne : (b == 0) = false ∨ 0 + lo ≠ 0 := by
              by_cases hb0 : b = 0
              · right; intro hlo0; apply h0; simp [hb0, show lo = 0 by omega]
              · left; exact beq_false_of_ne hb0
            have hs := checkBucketBigRec_sound hot4_lt hit4_lt hbig.1 lo hlo256 hne
            rw [Nat.zero_add, ← hot_enc, ← hit_enc,
              encodeBTree_slice hstride_pos (btreeWfOuter_get ho1 b) hot_bnd lo hlo256,
              encodeBTree_slice hstride_pos (btreeWfOuter_get hi1 b) hit_bnd lo hlo256] at hs
            exact hs
      exact hbk 256 (le_refl 256)
  exact hbal_rec 202 (le_refl 202) hbal

/-- Helper: if `sw1 + sw2` has no guard bits set, then `BigBlockOK.append` applies using a `decide` guard check. -/
theorem BigBlockOK.append_bool {M : ℕ}
    {rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    {ot1 it1 ot2 it2 : T4 ℕ} {sw1 sw2 : ℕ}
    (h1 : BigBlockOK M rs1 ot1 it1 sw1)
    (h2 : BigBlockOK M rs2 ot2 it2 sw2)
    (hgm : ((sw1 + sw2) &&& guardMask 54 10 M == 0) = true) :
    BigBlockOK M (rs1 ++ rs2) (ot1.add 4 ot2) (it1.add 4 it2) (sw1 + sw2) :=
  BigBlockOK.append h1 h2 (beq_iff_eq.mp hgm)

end SquareSite.Upper.Tile4x5BigFlow
