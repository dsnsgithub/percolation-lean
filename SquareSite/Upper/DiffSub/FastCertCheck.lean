module

public import SquareSite.Upper.DiffSub.TileCert

/-!
# Fast Pure-Kernel Certificate Checkers (`DecTrie`, Spanning-Forest Flows, Packed Buckets)

Provides non-indexed 10-way trie (`DecTrie`) checkers that avoid call-by-name thunk re-evaluation
and dependent-index overhead in Lean 4's kernel, while reusing all already-verified `TileCert`
and `Cert3x4Sig0..7` theorems.
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

/-! ### 1. Generic non-indexed 10-way trie for read-only literal tables -/

inductive DecTrie (α : Type)
  | leaf (v : α)
  | node (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : DecTrie α)

def DecTrie.get {α : Type} : DecTrie α → ℕ → α
  | .leaf v, _ => v
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, i =>
    match i % 10 with
    | 0 => a0.get (i / 10)
    | 1 => a1.get (i / 10)
    | 2 => a2.get (i / 10)
    | 3 => a3.get (i / 10)
    | 4 => a4.get (i / 10)
    | 5 => a5.get (i / 10)
    | 6 => a6.get (i / 10)
    | 7 => a7.get (i / 10)
    | 8 => a8.get (i / 10)
    | _ => a9.get (i / 10)

def DecTrie.checkList {α : Type} [BEq α] (tr : DecTrie α) (l : List α) : Bool :=
  ((List.range l.length).zip l).all fun (i, x) ↦ tr.get i == x

theorem DecTrie.get_of_checkList {α : Type} [BEq α] [LawfulBEq α]
    {tr : DecTrie α} {l : List α} (h : tr.checkList l = true)
    (i : ℕ) (hi : i < l.length) :
    tr.get i = l[i] := by
  unfold DecTrie.checkList at h
  rw [List.all_eq_true] at h
  have hmem : (i, l[i]) ∈ (List.range l.length).zip l := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hi], ?_⟩
    simp [List.getElem_zip]
  simpa using h _ hmem

/-! ### 2. Monomorphic depth-3 `IntDecTrie` for fast single-pass flow verification -/

inductive IntDecTrie
  | leaf (v : ℤ)
  | node (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : IntDecTrie)

def IntDecTrie.get : IntDecTrie → ℕ → ℤ
  | .leaf v, _ => v
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, i =>
    match i % 10 with
    | 0 => a0.get (i / 10)
    | 1 => a1.get (i / 10)
    | 2 => a2.get (i / 10)
    | 3 => a3.get (i / 10)
    | 4 => a4.get (i / 10)
    | 5 => a5.get (i / 10)
    | 6 => a6.get (i / 10)
    | 7 => a7.get (i / 10)
    | 8 => a8.get (i / 10)
    | _ => a9.get (i / 10)

def IntDecTrie.add : IntDecTrie → ℕ → ℤ → IntDecTrie
  | .leaf x, _, δ => .leaf (x + δ)
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, i, δ =>
    match i % 10 with
    | 0 => .node (a0.add (i / 10) δ) a1 a2 a3 a4 a5 a6 a7 a8 a9
    | 1 => .node a0 (a1.add (i / 10) δ) a2 a3 a4 a5 a6 a7 a8 a9
    | 2 => .node a0 a1 (a2.add (i / 10) δ) a3 a4 a5 a6 a7 a8 a9
    | 3 => .node a0 a1 a2 (a3.add (i / 10) δ) a4 a5 a6 a7 a8 a9
    | 4 => .node a0 a1 a2 a3 (a4.add (i / 10) δ) a5 a6 a7 a8 a9
    | 5 => .node a0 a1 a2 a3 a4 (a5.add (i / 10) δ) a6 a7 a8 a9
    | 6 => .node a0 a1 a2 a3 a4 a5 (a6.add (i / 10) δ) a7 a8 a9
    | 7 => .node a0 a1 a2 a3 a4 a5 a6 (a7.add (i / 10) δ) a8 a9
    | 8 => .node a0 a1 a2 a3 a4 a5 a6 a7 (a8.add (i / 10) δ) a9
    | _ => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 (a9.add (i / 10) δ)

def IntDecTrie.allNonneg : IntDecTrie → Bool
  | .leaf x => decide (0 ≤ x)
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    a0.allNonneg && a1.allNonneg && a2.allNonneg && a3.allNonneg && a4.allNonneg &&
    a5.allNonneg && a6.allNonneg && a7.allNonneg && a8.allNonneg && a9.allNonneg

/-- Uniform depth predicate for `IntDecTrie`. -/
def IntDecTrie.HasDepth : ℕ → IntDecTrie → Prop
  | 0, .leaf _ => True
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    a0.HasDepth d ∧ a1.HasDepth d ∧ a2.HasDepth d ∧ a3.HasDepth d ∧ a4.HasDepth d ∧
    a5.HasDepth d ∧ a6.HasDepth d ∧ a7.HasDepth d ∧ a8.HasDepth d ∧ a9.HasDepth d
  | _, _ => False

theorem IntDecTrie.hasDepth_add : ∀ {d : ℕ} {tr : IntDecTrie} (_ : tr.HasDepth d) (i : ℕ) (δ : ℤ),
    (tr.add i δ).HasDepth d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, h, i, δ => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    dsimp [IntDecTrie.add]
    split <;> exact ⟨
      by first | exact hasDepth_add h0 _ _ | exact h0,
      by first | exact hasDepth_add h1 _ _ | exact h1,
      by first | exact hasDepth_add h2 _ _ | exact h2,
      by first | exact hasDepth_add h3 _ _ | exact h3,
      by first | exact hasDepth_add h4 _ _ | exact h4,
      by first | exact hasDepth_add h5 _ _ | exact h5,
      by first | exact hasDepth_add h6 _ _ | exact h6,
      by first | exact hasDepth_add h7 _ _ | exact h7,
      by first | exact hasDepth_add h8 _ _ | exact h8,
      by first | exact hasDepth_add h9 _ _ | exact h9⟩

theorem IntDecTrie.get_add : ∀ {d : ℕ} {tr : IntDecTrie} (_ : tr.HasDepth d)
    {i j : ℕ} (hi : i < 10 ^ d) (hj : j < 10 ^ d) (δ : ℤ),
    (tr.add i δ).get j = if i = j then tr.get j + δ else tr.get j
  | 0, .leaf x, _, i, j, hi, hj, δ => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, h, i, j, hi, hj, δ => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    have hi' : i / 10 < 10 ^ d := by
      rw [pow_succ'] at hi; omega
    have hj' : j / 10 < 10 ^ d := by
      rw [pow_succ'] at hj; omega
    have hmod_i : i % 10 < 10 := Nat.mod_lt i (by omega)
    have hmod_j : j % 10 < 10 := Nat.mod_lt j (by omega)
    have hdiv_eq : i % 10 = j % 10 → (i = j ↔ i / 10 = j / 10) := fun hm ↦ by omega
    have hdiv_ne : i % 10 ≠ j % 10 → i ≠ j := fun hm ↦ by omega
    dsimp only [IntDecTrie.add]
    rcases hm_i : i % 10 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals try omega
    all_goals (
      rcases hm_j : j % 10 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
      all_goals try omega
      all_goals (simp only [IntDecTrie.get, hm_j]; first
        | (rw [get_add (by assumption) hi' hj' δ]; simp [hdiv_eq (by omega)])
        | (have hne : i ≠ j := hdiv_ne (by omega); simp [hne]))
    )

theorem IntDecTrie.allNonneg_spec : ∀ (tr : IntDecTrie),
    tr.allNonneg = true → ∀ i : ℕ, 0 ≤ tr.get i
  | .leaf x, h, _ => by simpa [IntDecTrie.allNonneg, IntDecTrie.get] using h
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, h, i => by
    simp only [IntDecTrie.allNonneg, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    dsimp only [IntDecTrie.get]
    split
    · exact allNonneg_spec a0 h0 _
    · exact allNonneg_spec a1 h1 _
    · exact allNonneg_spec a2 h2 _
    · exact allNonneg_spec a3 h3 _
    · exact allNonneg_spec a4 h4 _
    · exact allNonneg_spec a5 h5 _
    · exact allNonneg_spec a6 h6 _
    · exact allNonneg_spec a7 h7 _
    · exact allNonneg_spec a8 h8 _
    · exact allNonneg_spec a9 h9 _

/-- Fold flow edges `(idx, f)` using literal `hasseTrie`, adding `+f` at `u` and `-f` at `v`. -/
def foldFlowDecTrie (hasseTrie : DecTrie (ℕ × ℕ)) (init : IntDecTrie)
    (fList : List (ℕ × ℤ)) : IntDecTrie :=
  fList.foldl (fun tr (idx, f) ↦
    let uv := hasseTrie.get idx
    (tr.add uv.1 f).add uv.2 (-f)) init

theorem get_foldFlowDecTrie (hasseTrie : DecTrie (ℕ × ℕ)) :
    ∀ (fList : List (ℕ × ℤ)) (tr : IntDecTrie),
      tr.HasDepth 3 →
      (∀ e ∈ fList, (hasseTrie.get e.1).1 < 1000 ∧ (hasseTrie.get e.1).2 < 1000) →
      ∀ c < 1000,
        (foldFlowDecTrie hasseTrie tr fList).get c =
          tr.get c +
          (fList.map fun e ↦
            let uv := hasseTrie.get e.1
            (if uv.1 = c then e.2 else 0) - (if uv.2 = c then e.2 else 0)).sum
  | [], tr, _, _, c, _ => by simp [foldFlowDecTrie]
  | (idx, f) :: rest, tr, hd, hb, c, hc => by
    simp only [foldFlowDecTrie, List.foldl_cons, List.map_cons, List.sum_cons]
    have hhead := hb (idx, f) (by simp)
    have hrest : ∀ e ∈ rest, (hasseTrie.get e.1).1 < 1000 ∧ (hasseTrie.get e.1).2 < 1000 :=
      fun e he ↦ hb e (List.mem_cons_of_mem _ he)
    have hd1 := IntDecTrie.hasDepth_add hd (hasseTrie.get idx).1 f
    have hd2 := IntDecTrie.hasDepth_add hd1 (hasseTrie.get idx).2 (-f)
    change (foldFlowDecTrie hasseTrie ((tr.add (hasseTrie.get idx).1 f).add (hasseTrie.get idx).2 (-f)) rest).get c = _
    rw [get_foldFlowDecTrie hasseTrie rest _ hd2 hrest c hc]
    have h1000 : (10 : ℕ) ^ 3 = 1000 := by norm_num
    rw [IntDecTrie.get_add hd1 (by rw [h1000]; exact hhead.2) (by rw [h1000]; exact hc) (-f)]
    rw [IntDecTrie.get_add hd (by rw [h1000]; exact hhead.1) (by rw [h1000]; exact hc) f]
    split_ifs <;> ring

/-- Check a single flow mode against a precomputed negative-demand `IntDecTrie` (`negD.get c = -d[c]`). -/
def checkSingleModeFlow (hasseLen : ℕ) (hasseTrie : DecTrie (ℕ × ℕ))
    (negD : IntDecTrie) (fList : List (ℕ × ℤ)) : Bool :=
  (fList.all fun (idx, f) ↦ decide (idx < hasseLen ∧ 0 ≤ f)) &&
  (foldFlowDecTrie hasseTrie negD fList).allNonneg

/-- Verify `negD.get c = -((dPolyTrie.get c).getD m 0)` for all `c < M`. -/
def checkNegDMode (M : ℕ) (m : ℕ) (dPolyTrie : DecTrie (List ℤ)) (negD : IntDecTrie) : Bool :=
  (List.range M).all fun c ↦ negD.get c == -((dPolyTrie.get c).getD m 0)

/-! ### 3. Monomorphic depth-4 `NatDecTrie` for packed `BucketCounts` verification -/

/-- Pack 12 `BucketCounts` fields (each `< 65536`) into a single `ℕ` for fast GMP addition. -/
def packCounts (c : BucketCounts) : ℕ :=
  c.vin0 + 65536 * (c.vin1 + 65536 * (c.vin2 + 65536 * (c.vin3 + 65536 *
  (c.vout0 + 65536 * (c.vout1 + 65536 * (c.vout2 + 65536 * (c.vout3 + 65536 *
  (c.win0 + 65536 * (c.win1 + 65536 * (c.wout0 + 65536 * c.wout1))))))))))

def BucketCounts.bounded (c : BucketCounts) : Bool :=
  decide (c.vin0 < 65536 ∧ c.vin1 < 65536 ∧ c.vin2 < 65536 ∧ c.vin3 < 65536 ∧
          c.vout0 < 65536 ∧ c.vout1 < 65536 ∧ c.vout2 < 65536 ∧ c.vout3 < 65536 ∧
          c.win0 < 65536 ∧ c.win1 < 65536 ∧ c.wout0 < 65536 ∧ c.wout1 < 65536)

theorem packCounts_add (a b : BucketCounts) :
    packCounts (a.add b) = packCounts a + packCounts b := by
  unfold packCounts BucketCounts.add; ring

theorem packCounts_zero : packCounts BucketCounts.zero = 0 := rfl

private theorem pack12_inj {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : ℕ}
    (ha0 : a0 < 65536) (ha1 : a1 < 65536) (ha2 : a2 < 65536) (ha3 : a3 < 65536)
    (ha4 : a4 < 65536) (ha5 : a5 < 65536) (ha6 : a6 < 65536) (ha7 : a7 < 65536)
    (ha8 : a8 < 65536) (ha9 : a9 < 65536) (ha10 : a10 < 65536) (ha11 : a11 < 65536)
    (hb0 : b0 < 65536) (hb1 : b1 < 65536) (hb2 : b2 < 65536) (hb3 : b3 < 65536)
    (hb4 : b4 < 65536) (hb5 : b5 < 65536) (hb6 : b6 < 65536) (hb7 : b7 < 65536)
    (hb8 : b8 < 65536) (hb9 : b9 < 65536) (hb10 : b10 < 65536) (hb11 : b11 < 65536)
    (heq : a0 + 65536 * (a1 + 65536 * (a2 + 65536 * (a3 + 65536 *
           (a4 + 65536 * (a5 + 65536 * (a6 + 65536 * (a7 + 65536 *
           (a8 + 65536 * (a9 + 65536 * (a10 + 65536 * a11)))))))))) =
           b0 + 65536 * (b1 + 65536 * (b2 + 65536 * (b3 + 65536 *
           (b4 + 65536 * (b5 + 65536 * (b6 + 65536 * (b7 + 65536 *
           (b8 + 65536 * (b9 + 65536 * (b10 + 65536 * b11))))))))))) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧
    a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 ∧ a10 = b10 ∧ a11 = b11 := by
  have step : ∀ x y X Y : ℕ, x < 65536 → y < 65536 → x + 65536 * X = y + 65536 * Y →
      x = y ∧ X = Y := fun x y X Y hx hy h ↦ by
    have hmod := congrArg (· % 65536) h
    have hdiv := congrArg (· / 65536) h
    simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 65536),
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
      Nat.zero_add] at hmod hdiv
    exact ⟨hmod, hdiv⟩
  obtain ⟨h0, heq⟩ := step _ _ _ _ ha0 hb0 heq
  obtain ⟨h1, heq⟩ := step _ _ _ _ ha1 hb1 heq
  obtain ⟨h2, heq⟩ := step _ _ _ _ ha2 hb2 heq
  obtain ⟨h3, heq⟩ := step _ _ _ _ ha3 hb3 heq
  obtain ⟨h4, heq⟩ := step _ _ _ _ ha4 hb4 heq
  obtain ⟨h5, heq⟩ := step _ _ _ _ ha5 hb5 heq
  obtain ⟨h6, heq⟩ := step _ _ _ _ ha6 hb6 heq
  obtain ⟨h7, heq⟩ := step _ _ _ _ ha7 hb7 heq
  obtain ⟨h8, heq⟩ := step _ _ _ _ ha8 hb8 heq
  obtain ⟨h9, heq⟩ := step _ _ _ _ ha9 hb9 heq
  obtain ⟨h10, h11⟩ := step _ _ _ _ ha10 hb10 heq
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem packCounts_inj {a b : BucketCounts} (ha : a.bounded = true) (hb : b.bounded = true)
    (heq : packCounts a = packCounts b) : a = b := by
  cases a; cases b
  simp only [BucketCounts.bounded, decide_eq_true_eq] at ha hb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    pack12_inj ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1
      ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1
      ha.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
      hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2 heq
  congr

inductive NatDecTrie
  | leaf (v : ℕ)
  | node (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : NatDecTrie)

def NatDecTrie.zero : ℕ → NatDecTrie
  | 0 => .leaf 0
  | d + 1 => let c := NatDecTrie.zero d; .node c c c c c c c c c c

def NatDecTrie.get : NatDecTrie → ℕ → ℕ
  | .leaf v, _ => v
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, i =>
    match i % 10 with
    | 0 => a0.get (i / 10)
    | 1 => a1.get (i / 10)
    | 2 => a2.get (i / 10)
    | 3 => a3.get (i / 10)
    | 4 => a4.get (i / 10)
    | 5 => a5.get (i / 10)
    | 6 => a6.get (i / 10)
    | 7 => a7.get (i / 10)
    | 8 => a8.get (i / 10)
    | _ => a9.get (i / 10)

def NatDecTrie.add : NatDecTrie → ℕ → ℕ → NatDecTrie
  | .leaf x, _, δ => .leaf (x + δ)
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, i, δ =>
    match i % 10 with
    | 0 => .node (a0.add (i / 10) δ) a1 a2 a3 a4 a5 a6 a7 a8 a9
    | 1 => .node a0 (a1.add (i / 10) δ) a2 a3 a4 a5 a6 a7 a8 a9
    | 2 => .node a0 a1 (a2.add (i / 10) δ) a3 a4 a5 a6 a7 a8 a9
    | 3 => .node a0 a1 a2 (a3.add (i / 10) δ) a4 a5 a6 a7 a8 a9
    | 4 => .node a0 a1 a2 a3 (a4.add (i / 10) δ) a5 a6 a7 a8 a9
    | 5 => .node a0 a1 a2 a3 a4 (a5.add (i / 10) δ) a6 a7 a8 a9
    | 6 => .node a0 a1 a2 a3 a4 a5 (a6.add (i / 10) δ) a7 a8 a9
    | 7 => .node a0 a1 a2 a3 a4 a5 a6 (a7.add (i / 10) δ) a8 a9
    | 8 => .node a0 a1 a2 a3 a4 a5 a6 a7 (a8.add (i / 10) δ) a9
    | _ => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 (a9.add (i / 10) δ)

def NatDecTrie.zipAdd : NatDecTrie → NatDecTrie → NatDecTrie
  | .leaf x, .leaf y => .leaf (x + y)
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, .node b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    .node (a0.zipAdd b0) (a1.zipAdd b1) (a2.zipAdd b2) (a3.zipAdd b3) (a4.zipAdd b4)
          (a5.zipAdd b5) (a6.zipAdd b6) (a7.zipAdd b7) (a8.zipAdd b8) (a9.zipAdd b9)
  | t, _ => t

def NatDecTrie.beq : NatDecTrie → NatDecTrie → Bool
  | .leaf x, .leaf y => x == y
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, .node b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    a0.beq b0 && a1.beq b1 && a2.beq b2 && a3.beq b3 && a4.beq b4 &&
    a5.beq b5 && a6.beq b6 && a7.beq b7 && a8.beq b8 && a9.beq b9
  | _, _ => false

def NatDecTrie.HasDepth : ℕ → NatDecTrie → Prop
  | 0, .leaf _ => True
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    a0.HasDepth d ∧ a1.HasDepth d ∧ a2.HasDepth d ∧ a3.HasDepth d ∧ a4.HasDepth d ∧
    a5.HasDepth d ∧ a6.HasDepth d ∧ a7.HasDepth d ∧ a8.HasDepth d ∧ a9.HasDepth d
  | _, _ => False

theorem NatDecTrie.hasDepth_zero : ∀ d, (NatDecTrie.zero d).HasDepth d
  | 0 => trivial
  | d + 1 =>
    let h := hasDepth_zero d
    ⟨h, h, h, h, h, h, h, h, h, h⟩

theorem NatDecTrie.get_zero : ∀ d i, (NatDecTrie.zero d).get i = 0
  | 0, _ => rfl
  | d + 1, i => by
    dsimp only [NatDecTrie.zero, NatDecTrie.get]
    split <;> exact get_zero d _

theorem NatDecTrie.hasDepth_add : ∀ {d : ℕ} {tr : NatDecTrie} (_ : tr.HasDepth d) (i δ : ℕ),
    (tr.add i δ).HasDepth d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, h, i, δ => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    dsimp [NatDecTrie.add]
    split <;> exact ⟨
      by first | exact hasDepth_add h0 _ _ | exact h0,
      by first | exact hasDepth_add h1 _ _ | exact h1,
      by first | exact hasDepth_add h2 _ _ | exact h2,
      by first | exact hasDepth_add h3 _ _ | exact h3,
      by first | exact hasDepth_add h4 _ _ | exact h4,
      by first | exact hasDepth_add h5 _ _ | exact h5,
      by first | exact hasDepth_add h6 _ _ | exact h6,
      by first | exact hasDepth_add h7 _ _ | exact h7,
      by first | exact hasDepth_add h8 _ _ | exact h8,
      by first | exact hasDepth_add h9 _ _ | exact h9⟩

theorem NatDecTrie.get_add : ∀ {d : ℕ} {tr : NatDecTrie} (_ : tr.HasDepth d)
    {i j : ℕ} (hi : i < 10 ^ d) (hj : j < 10 ^ d) (δ : ℕ),
    (tr.add i δ).get j = if i = j then tr.get j + δ else tr.get j
  | 0, .leaf x, _, i, j, hi, hj, δ => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, h, i, j, hi, hj, δ => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    have hi' : i / 10 < 10 ^ d := by rw [pow_succ'] at hi; omega
    have hj' : j / 10 < 10 ^ d := by rw [pow_succ'] at hj; omega
    have hmod_i : i % 10 < 10 := Nat.mod_lt i (by omega)
    have hmod_j : j % 10 < 10 := Nat.mod_lt j (by omega)
    have hdiv_eq : i % 10 = j % 10 → (i = j ↔ i / 10 = j / 10) := fun hm ↦ by omega
    have hdiv_ne : i % 10 ≠ j % 10 → i ≠ j := fun hm ↦ by omega
    dsimp only [NatDecTrie.add]
    rcases hm_i : i % 10 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals try omega
    all_goals (
      rcases hm_j : j % 10 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
      all_goals try omega
      all_goals (simp only [NatDecTrie.get, hm_j]; first
        | (rw [get_add (by assumption) hi' hj' δ]; simp [hdiv_eq (by omega)])
        | (have hne : i ≠ j := hdiv_ne (by omega); simp [hne]))
    )

theorem NatDecTrie.get_zipAdd : ∀ {d : ℕ} {t1 t2 : NatDecTrie} (_ : t1.HasDepth d) (_ : t2.HasDepth d) (i : ℕ),
    (t1.zipAdd t2).get i = t1.get i + t2.get i
  | 0, .leaf _, .leaf _, _, _, _ => rfl
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, .node b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, ha, hb, i => by
    obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := hb
    dsimp only [NatDecTrie.zipAdd, NatDecTrie.get]
    split
    · exact get_zipAdd ha0 hb0 _
    · exact get_zipAdd ha1 hb1 _
    · exact get_zipAdd ha2 hb2 _
    · exact get_zipAdd ha3 hb3 _
    · exact get_zipAdd ha4 hb4 _
    · exact get_zipAdd ha5 hb5 _
    · exact get_zipAdd ha6 hb6 _
    · exact get_zipAdd ha7 hb7 _
    · exact get_zipAdd ha8 hb8 _
    · exact get_zipAdd ha9 hb9 _

theorem NatDecTrie.eq_of_beq : ∀ {t1 t2 : NatDecTrie},
    t1.beq t2 = true → ∀ i : ℕ, t1.get i = t2.get i
  | .leaf x, .leaf y, h, _ => by simpa [NatDecTrie.beq, NatDecTrie.get] using h
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, .node b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, h, i => by
    simp only [NatDecTrie.beq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    dsimp only [NatDecTrie.get]
    split
    · exact eq_of_beq h0 _
    · exact eq_of_beq h1 _
    · exact eq_of_beq h2 _
    · exact eq_of_beq h3 _
    · exact eq_of_beq h4 _
    · exact eq_of_beq h5 _
    · exact eq_of_beq h6 _
    · exact eq_of_beq h7 _
    · exact eq_of_beq h8 _
    · exact eq_of_beq h9 _
  | .leaf _, .node _ _ _ _ _ _ _ _ _ _, h, _ => by simp [NatDecTrie.beq] at h
  | .node _ _ _ _ _ _ _ _ _ _, .leaf _, h, _ => by simp [NatDecTrie.beq] at h

/-- Accumulate packed `pairCounts` over a list of pairs into a depth-4 `NatDecTrie`. -/
def accumPackedBuckets (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : NatDecTrie :=
  ps.foldl (fun tr (ma, mb, _, _, bIdx) ↦ tr.add bIdx (packCounts (pairCounts ma mb)))
    (NatDecTrie.zero 4)

theorem accumPackedBuckets_get_eq :
    ∀ (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (trN : NatDecTrie) (trB : BinTrie BucketCounts 12),
      trN.HasDepth 4 →
      (∀ i < 4096, trN.get i = packCounts (trB.get i)) →
      (∀ p ∈ ps, p.2.2.2.2 < 4096) →
      ∀ i < 4096,
        (ps.foldl (fun tr (ma, mb, _, _, bIdx) ↦ tr.add bIdx (packCounts (pairCounts ma mb))) trN).get i =
        packCounts ((ps.foldl (fun tr (ma, mb, _, _, bIdx) ↦ tr.modify bIdx (fun old ↦ old.add (pairCounts ma mb))) trB).get i)
  | [], trN, trB, _, heq, _, i, hi => heq i hi
  | (ma, mb, c, sym, bIdx) :: rest, trN, trB, hd, heq, hb, i, hi => by
    simp only [List.foldl_cons]
    have hb0 : bIdx < 4096 := hb (ma, mb, c, sym, bIdx) (by simp)
    have hrest : ∀ p ∈ rest, p.2.2.2.2 < 4096 := fun p hp ↦ hb p (List.mem_cons_of_mem _ hp)
    apply accumPackedBuckets_get_eq rest _ _ (NatDecTrie.hasDepth_add hd _ _) _ hrest i hi
    intro j hj
    have h104 : (10 : ℕ) ^ 4 = 10000 := by norm_num
    have h212 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    rw [NatDecTrie.get_add hd (by rw [h104]; omega) (by rw [h104]; omega)]
    rw [BinTrie.get_modify trB bIdx j _ (by rw [h212]; exact hb0) (by rw [h212]; exact hj)]
    by_cases hbj : bIdx = j
    · subst hbj; simp only [↓reduceIte, packCounts_add, heq bIdx hb0]
    · simp only [hbj, ↓reduceIte, heq j hj]

/-! ### 4. Fast Hasse, Bucket, Polynomial, and Interval Monotonicity Bridge -/

/-- Fast Hasse check using literal `DecTrie`s (zero `BinTrie.ofList` thunks). -/
def checkHasseFast (M : ℕ) (repSigDec : DecTrie ℕ) (repSymSigDec : DecTrie (ℕ × ℕ × ℕ × ℕ))
    (hasseEdges : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (hasseEdges.length ≤ 8192) &&
  (hasseEdges.all fun (u, v, sym) ↦
    let su := getSymSig (repSymSigDec.get u) sym
    let sv := repSigDec.get v
    decide (u < M ∧ v < M ∧ sym < 4) && ((su &&& sv) == su))

/-- Fast pair metadata check using literal `bucketMetaDec`. -/
def checkPairMetaFast (B : ℕ) (bucketMetaDec : DecTrie (ℕ × ℕ × ℕ × ℕ))
    (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  ps.all fun (ma, mb, c, _, bIdx) ↦
    decide (bIdx < B) &&
    (bucketMetaDec.get bIdx == (c, pop12 ma, pop6 mb, pop6 (checkerMask34 ma)))

/-- Fast bucket bounds check. -/
def checkBucketBounds (M : ℕ) (buckets : List AggBucket) : Bool :=
  decide (buckets.length ≤ 4096) &&
  (buckets.all fun b ↦
    decide (b.c < M ∧ b.na ≤ 12 ∧ b.nb ≤ b.kc ∧ b.kc ≤ 6) && b.cnt.bounded)

/-- Verify `dPolyTrie` (depth-3 `DecTrie (List ℤ)`) matches `buckets` for an interval `iw`
by folding `buckets` into a depth-3 `DecTrie` of length-18 lists. -/
def addPoly18 (a b : List ℤ) : List ℤ :=
  List.zipWith (· + ·) a b

def polyDecAdd : DecTrie (List ℤ) → ℕ → List ℤ → DecTrie (List ℤ)
  | .leaf x, _, p => .leaf (addPoly18 x p)
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, i, p =>
    match i % 10 with
    | 0 => .node (polyDecAdd a0 (i / 10) p) a1 a2 a3 a4 a5 a6 a7 a8 a9
    | 1 => .node a0 (polyDecAdd a1 (i / 10) p) a2 a3 a4 a5 a6 a7 a8 a9
    | 2 => .node a0 a1 (polyDecAdd a2 (i / 10) p) a3 a4 a5 a6 a7 a8 a9
    | 3 => .node a0 a1 a2 (polyDecAdd a3 (i / 10) p) a4 a5 a6 a7 a8 a9
    | 4 => .node a0 a1 a2 a3 (polyDecAdd a4 (i / 10) p) a5 a6 a7 a8 a9
    | 5 => .node a0 a1 a2 a3 a4 (polyDecAdd a5 (i / 10) p) a6 a7 a8 a9
    | 6 => .node a0 a1 a2 a3 a4 a5 (polyDecAdd a6 (i / 10) p) a7 a8 a9
    | 7 => .node a0 a1 a2 a3 a4 a5 a6 (polyDecAdd a7 (i / 10) p) a8 a9
    | 8 => .node a0 a1 a2 a3 a4 a5 a6 a7 (polyDecAdd a8 (i / 10) p) a9
    | _ => .node a0 a1 a2 a3 a4 a5 a6 a7 a8 (polyDecAdd a9 (i / 10) p)

def polyDecZero : ℕ → DecTrie (List ℤ)
  | 0 => .leaf (List.replicate 18 0)
  | d + 1 => let c := polyDecZero d; .node c c c c c c c c c c

def polyDecBeq : DecTrie (List ℤ) → DecTrie (List ℤ) → Bool
  | .leaf x, .leaf y => x == y
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, .node b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    polyDecBeq a0 b0 && polyDecBeq a1 b1 && polyDecBeq a2 b2 && polyDecBeq a3 b3 &&
    polyDecBeq a4 b4 && polyDecBeq a5 b5 && polyDecBeq a6 b6 && polyDecBeq a7 b7 &&
    polyDecBeq a8 b8 && polyDecBeq a9 b9
  | _, _ => false

def accumPolysDec (iw : IntervalWeights) (buckets : List AggBucket) : DecTrie (List ℤ) :=
  buckets.foldl (fun tr b ↦ polyDecAdd tr b.c (bucketPoly17 iw b.na b.nb b.kc b.cnt)) (polyDecZero 3)

def DecTrie.HasDepth {α : Type} : ℕ → DecTrie α → Prop
  | 0, .leaf _ => True
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    a0.HasDepth d ∧ a1.HasDepth d ∧ a2.HasDepth d ∧ a3.HasDepth d ∧ a4.HasDepth d ∧
    a5.HasDepth d ∧ a6.HasDepth d ∧ a7.HasDepth d ∧ a8.HasDepth d ∧ a9.HasDepth d
  | _, _ => False

theorem polyDecZero_hasDepth : ∀ d, (polyDecZero d).HasDepth d
  | 0 => trivial
  | d + 1 => let h := polyDecZero_hasDepth d; ⟨h, h, h, h, h, h, h, h, h, h⟩

theorem polyDecZero_get : ∀ d i, (polyDecZero d).get i = List.replicate 18 0
  | 0, _ => rfl
  | d + 1, i => by dsimp only [polyDecZero, DecTrie.get]; split <;> exact polyDecZero_get d _

theorem polyDecAdd_hasDepth : ∀ {d : ℕ} {tr : DecTrie (List ℤ)} (_ : tr.HasDepth d) (i : ℕ) (p : List ℤ),
    (polyDecAdd tr i p).HasDepth d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, h, i, p => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    dsimp [polyDecAdd]
    split <;> exact ⟨
      by first | exact polyDecAdd_hasDepth h0 _ _ | exact h0,
      by first | exact polyDecAdd_hasDepth h1 _ _ | exact h1,
      by first | exact polyDecAdd_hasDepth h2 _ _ | exact h2,
      by first | exact polyDecAdd_hasDepth h3 _ _ | exact h3,
      by first | exact polyDecAdd_hasDepth h4 _ _ | exact h4,
      by first | exact polyDecAdd_hasDepth h5 _ _ | exact h5,
      by first | exact polyDecAdd_hasDepth h6 _ _ | exact h6,
      by first | exact polyDecAdd_hasDepth h7 _ _ | exact h7,
      by first | exact polyDecAdd_hasDepth h8 _ _ | exact h8,
      by first | exact polyDecAdd_hasDepth h9 _ _ | exact h9⟩

theorem polyDecAdd_get : ∀ {d : ℕ} {tr : DecTrie (List ℤ)} (_ : tr.HasDepth d)
    {i j : ℕ} (hi : i < 10 ^ d) (hj : j < 10 ^ d) (p : List ℤ),
    (polyDecAdd tr i p).get j = if i = j then addPoly18 (tr.get j) p else tr.get j
  | 0, .leaf _, _, i, j, hi, hj, p => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  | d + 1, .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, h, i, j, hi, hj, p => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    have hi' : i / 10 < 10 ^ d := by rw [pow_succ'] at hi; omega
    have hj' : j / 10 < 10 ^ d := by rw [pow_succ'] at hj; omega
    have hmod_i : i % 10 < 10 := Nat.mod_lt i (by omega)
    have hmod_j : j % 10 < 10 := Nat.mod_lt j (by omega)
    have hdiv_eq : i % 10 = j % 10 → (i = j ↔ i / 10 = j / 10) := fun hm ↦ by omega
    have hdiv_ne : i % 10 ≠ j % 10 → i ≠ j := fun hm ↦ by omega
    dsimp only [polyDecAdd]
    rcases hm_i : i % 10 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals try omega
    all_goals (
      rcases hm_j : j % 10 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
      all_goals try omega
      all_goals (simp only [DecTrie.get, hm_j]; first
        | (rw [polyDecAdd_get ‹_› hi' hj' p]; simp [hdiv_eq (by omega)])
        | (have hne : i ≠ j := hdiv_ne (by omega); simp [hne]))
    )

theorem polyDecBeq_spec : ∀ {t1 t2 : DecTrie (List ℤ)},
    polyDecBeq t1 t2 = true → ∀ i : ℕ, t1.get i = t2.get i
  | .leaf x, .leaf y, h, _ => by simpa [polyDecBeq, DecTrie.get] using h
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, .node b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, h, i => by
    simp only [polyDecBeq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    dsimp only [DecTrie.get]
    split
    · exact polyDecBeq_spec h0 _
    · exact polyDecBeq_spec h1 _
    · exact polyDecBeq_spec h2 _
    · exact polyDecBeq_spec h3 _
    · exact polyDecBeq_spec h4 _
    · exact polyDecBeq_spec h5 _
    · exact polyDecBeq_spec h6 _
    · exact polyDecBeq_spec h7 _
    · exact polyDecBeq_spec h8 _
    · exact polyDecBeq_spec h9 _
  | .leaf _, .node _ _ _ _ _ _ _ _ _ _, h, _ => by simp [polyDecBeq] at h
  | .node _ _ _ _ _ _ _ _ _ _, .leaf _, h, _ => by simp [polyDecBeq] at h

theorem accumPolysDec_getD_eq (iw : IntervalWeights) (m : ℕ) (hm : m < 18) :
    ∀ (buckets : List AggBucket) (trD : DecTrie (List ℤ)) (trI : IntTrie 10),
      trD.HasDepth 3 →
      (∀ c < 1000, (trD.get c).length = 18 ∧ (trD.get c).getD m 0 = trI.get c) →
      (∀ b ∈ buckets, b.c < 1000 ∧ b.na ≤ 12 ∧ b.nb ≤ b.kc ∧ b.kc ≤ 6) →
      ∀ c < 1000,
        ((buckets.foldl (fun tr b ↦ polyDecAdd tr b.c (bucketPoly17 iw b.na b.nb b.kc b.cnt)) trD).get c).getD m 0 =
        ((accumBucketPolys iw buckets).foldl (fun tr (c, p) ↦ tr.addAt c (p.getD m 0)) trI).get c
  | [], trD, trI, _, heq, _, c, hc => (heq c hc).2
  | b :: rest, trD, trI, hd, heq, hb, c, hc => by
    simp only [accumBucketPolys, List.map_cons, List.foldl_cons]
    have hb0 := hb b (by simp)
    have hrest : ∀ x ∈ rest, x.c < 1000 ∧ x.na ≤ 12 ∧ x.nb ≤ x.kc ∧ x.kc ≤ 6 :=
      fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)
    have hbp_len : (bucketPoly17 iw b.na b.nb b.kc b.cnt).length = 18 :=
      bucketPoly17_length iw _ _ _ _ hb0.2.1 hb0.2.2.1 hb0.2.2.2
    apply accumPolysDec_getD_eq iw m hm rest _ _ (polyDecAdd_hasDepth hd _ _) _ hrest c hc
    intro j hj
    have h103 : (10 : ℕ) ^ 3 = 1000 := by norm_num
    have h210 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [polyDecAdd_get hd (by rw [h103]; exact hb0.1) (by rw [h103]; exact hj)]
    rw [IntTrie.get_addAt trI b.c j _ (by rw [h210]; omega) (by rw [h210]; omega)]
    by_cases hbj : b.c = j
    · subst hbj
      simp only [↓reduceIte, addPoly18]
      have hlen1 : (trD.get b.c).length = 18 := (heq b.c hj).1
      have hzlen : (List.zipWith (· + ·) (trD.get b.c) (bucketPoly17 iw b.na b.nb b.kc b.cnt)).length = 18 := by
        simp [hlen1, hbp_len]
      refine ⟨hzlen, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hzlen]; exact hm),
          List.getElem?_eq_getElem (by rw [hbp_len]; exact hm),
          Option.getD_some, Option.getD_some, List.getElem_zipWith]
      have hget1 : (trD.get b.c)[m]'(by rw [hlen1]; exact hm) = trI.get b.c := by
        have := (heq b.c hj).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen1]; exact hm),
            Option.getD_some] at this
        exact this
      rw [hget1]
    · simp only [hbj, ↓reduceIte, add_zero]
      exact heq j hj

/-- Bridge lemma: deduce `checkHasse` from `checkHasseFast` + `DecTrie.checkList`. -/
theorem checkHasse_of_fast {M : ℕ} (hM : M ≤ 1024)
    {repSigs : List ℕ} (hsig_len : repSigs.length = M)
    {repSymSigs : List (ℕ × ℕ × ℕ × ℕ)} (hsym_len : repSymSigs.length = M)
    {repSigDec : DecTrie ℕ} (hrepSigDec : repSigDec.checkList repSigs = true)
    {repSymSigDec : DecTrie (ℕ × ℕ × ℕ × ℕ)} (hrepSymSigDec : repSymSigDec.checkList repSymSigs = true)
    {hasseEdges : List (ℕ × ℕ × ℕ)}
    (hfast : checkHasseFast M repSigDec repSymSigDec hasseEdges = true) :
    checkHasse M (BinTrie.ofList 0 10 repSigs)
      (BinTrie.ofList (0, 0, 0, 0) 10 repSymSigs) hasseEdges = true := by
  simp only [checkHasseFast, checkHasse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hfast ⊢
  refine ⟨hfast.1, fun e he ↦ ?_⟩
  obtain ⟨⟨hu, hv, hsym⟩, hle⟩ := hfast.2 e he
  refine ⟨⟨hu, hv, hsym⟩, ?_⟩
  have h210 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have hU1 := DecTrie.get_of_checkList hrepSymSigDec e.1 (by rw [hsym_len]; exact hu)
  have hV1 := DecTrie.get_of_checkList hrepSigDec e.2.1 (by rw [hsig_len]; exact hv)
  have hU2 := BinTrie.get_ofList (0, 0, 0, 0) 10 repSymSigs e.1 (by rw [hsym_len, h210]; exact hM) (by rw [hsym_len]; exact hu)
  have hV2 := BinTrie.get_ofList 0 10 repSigs e.2.1 (by rw [hsig_len, h210]; exact hM) (by rw [hsig_len]; exact hv)
  rw [hU2, hV2, ← hU1, ← hV1]
  exact hle


private theorem pairCounts_le_4 (ma mb : ℕ) :
    let c := pairCounts ma mb
    c.vin0 ≤ 4 ∧ c.vin1 ≤ 4 ∧ c.vin2 ≤ 4 ∧ c.vin3 ≤ 4 ∧
    c.vout0 ≤ 4 ∧ c.vout1 ≤ 4 ∧ c.vout2 ≤ 4 ∧ c.vout3 ≤ 4 ∧
    c.win0 ≤ 4 ∧ c.win1 ≤ 4 ∧ c.wout0 ≤ 4 ∧ c.wout1 ≤ 4 := by
  have hb : ∀ (b : Bool), (if b then (1 : ℕ) else 0) ≤ 1 := fun b ↦ by cases b <;> decide
  have hnb : ∀ (b : Bool), (if b then (0 : ℕ) else 1) ≤ 1 := fun b ↦ by cases b <;> decide
  have hcb : ∀ (c b : Bool), (if c then (if b then (1 : ℕ) else 0) else 0) ≤ 1 := fun c b ↦ by
    cases c <;> cases b <;> decide
  have hcnb : ∀ (c b : Bool), (if c then (if b then (0 : ℕ) else 1) else 0) ≤ 1 := fun c b ↦ by
    cases c <;> cases b <;> decide
  dsimp only [pairCounts]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hb (testBitN ma 0); have := hb (testBitN ma 2); have := hb (testBitN ma 9); have := hb (testBitN ma 11); omega
  · have := hb (testBitN ma 3); have := hb (testBitN ma 5); have := hb (testBitN ma 6); have := hb (testBitN ma 8); omega
  · have := hb (testBitN ma 1); have := hb (testBitN ma 10); omega
  · have := hb (testBitN ma 4); have := hb (testBitN ma 7); omega
  · omega
  · omega
  · omega
  · omega
  · have := hcb (testBitN (checkerMask34 ma) 0) (testBitN mb 0)
    have := hcb (testBitN (checkerMask34 ma) 1) (testBitN mb 1)
    have := hcb (testBitN (checkerMask34 ma) 4) (testBitN mb 4)
    have := hcb (testBitN (checkerMask34 ma) 5) (testBitN mb 5); omega
  · have := hcb (testBitN (checkerMask34 ma) 2) (testBitN mb 2)
    have := hcb (testBitN (checkerMask34 ma) 3) (testBitN mb 3); omega
  · have := hcnb (testBitN (checkerMask34 ma) 0) (testBitN mb 0)
    have := hcnb (testBitN (checkerMask34 ma) 1) (testBitN mb 1)
    have := hcnb (testBitN (checkerMask34 ma) 4) (testBitN mb 4)
    have := hcnb (testBitN (checkerMask34 ma) 5) (testBitN mb 5); omega
  · have := hcnb (testBitN (checkerMask34 ma) 2) (testBitN mb 2)
    have := hcnb (testBitN (checkerMask34 ma) 3) (testBitN mb 3); omega

private theorem accumBuckets_foldl_le :
    ∀ (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (tr : BinTrie BucketCounts 12) (B : ℕ),
      (∀ p ∈ ps, p.2.2.2.2 < 4096) →
      (∀ i < 4096,
        let c := tr.get i
        c.vin0 ≤ B ∧ c.vin1 ≤ B ∧ c.vin2 ≤ B ∧ c.vin3 ≤ B ∧
        c.vout0 ≤ B ∧ c.vout1 ≤ B ∧ c.vout2 ≤ B ∧ c.vout3 ≤ B ∧
        c.win0 ≤ B ∧ c.win1 ≤ B ∧ c.wout0 ≤ B ∧ c.wout1 ≤ B) →
      ∀ i < 4096,
        let c := (ps.foldl (fun tr (ma, mb, _, _, bIdx) ↦ tr.modify bIdx fun old ↦ old.add (pairCounts ma mb)) tr).get i
        c.vin0 ≤ B + 4 * ps.length ∧ c.vin1 ≤ B + 4 * ps.length ∧
        c.vin2 ≤ B + 4 * ps.length ∧ c.vin3 ≤ B + 4 * ps.length ∧
        c.vout0 ≤ B + 4 * ps.length ∧ c.vout1 ≤ B + 4 * ps.length ∧
        c.vout2 ≤ B + 4 * ps.length ∧ c.vout3 ≤ B + 4 * ps.length ∧
        c.win0 ≤ B + 4 * ps.length ∧ c.win1 ≤ B + 4 * ps.length ∧
        c.wout0 ≤ B + 4 * ps.length ∧ c.wout1 ≤ B + 4 * ps.length
  | [], tr, B, _, hB, i, hi => by simpa using hB i hi
  | (ma, mb, s1, s2, bIdx) :: rest, tr, B, hp, hB, i, hi => by
    simp only [List.foldl_cons, List.length_cons]
    have hp0 : bIdx < 4096 := hp (ma, mb, s1, s2, bIdx) (by simp)
    have hprest : ∀ q ∈ rest, q.2.2.2.2 < 4096 := fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    have hstep : ∀ j < 4096,
        let c := (tr.modify bIdx (fun old ↦ old.add (pairCounts ma mb))).get j
        c.vin0 ≤ B + 4 ∧ c.vin1 ≤ B + 4 ∧ c.vin2 ≤ B + 4 ∧ c.vin3 ≤ B + 4 ∧
        c.vout0 ≤ B + 4 ∧ c.vout1 ≤ B + 4 ∧ c.vout2 ≤ B + 4 ∧ c.vout3 ≤ B + 4 ∧
        c.win0 ≤ B + 4 ∧ c.win1 ≤ B + 4 ∧ c.wout0 ≤ B + 4 ∧ c.wout1 ≤ B + 4 := by
      intro j hj
      have h212 : (2 : ℕ) ^ 12 = 4096 := by norm_num
      rw [BinTrie.get_modify tr bIdx j _ (by rw [h212]; exact hp0) (by rw [h212]; exact hj)]
      by_cases heq : bIdx = j
      · simp only [heq, ↓reduceIte, BucketCounts.add]
        have h1 := hB j hj
        have h2 := pairCounts_le_4 ma mb
        omega
      · simp only [heq, ↓reduceIte]
        have h1 := hB j hj; omega
    have hrec := accumBuckets_foldl_le rest _ (B + 4) hprest hstep i hi
    dsimp only at hrec ⊢
    omega

theorem bounded_accumBuckets_of_length_le {ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hlen : ps.length ≤ 16000) (hp : ∀ p ∈ ps, p.2.2.2.2 < 4096)
    (i : ℕ) (hi : i < 4096) : ((accumBuckets ps).get i).bounded = true := by
  have h := accumBuckets_foldl_le ps (BinTrie.const BucketCounts.zero 12) 0 hp
    (fun j _ ↦ by simp [BinTrie.get_const, BucketCounts.zero]) i hi
  change let c := (accumBuckets ps).get i;
    c.vin0 ≤ 0 + 4 * ps.length ∧ c.vin1 ≤ 0 + 4 * ps.length ∧
    c.vin2 ≤ 0 + 4 * ps.length ∧ c.vin3 ≤ 0 + 4 * ps.length ∧
    c.vout0 ≤ 0 + 4 * ps.length ∧ c.vout1 ≤ 0 + 4 * ps.length ∧
    c.vout2 ≤ 0 + 4 * ps.length ∧ c.vout3 ≤ 0 + 4 * ps.length ∧
    c.win0 ≤ 0 + 4 * ps.length ∧ c.win1 ≤ 0 + 4 * ps.length ∧
    c.wout0 ≤ 0 + 4 * ps.length ∧ c.wout1 ≤ 0 + 4 * ps.length at h
  dsimp only at h
  unfold BucketCounts.bounded
  rw [decide_eq_true_eq]
  omega

/-- Bridge lemma: deduce `checkBuckets` from packed `NatDecTrie` + literal `bucketMetaDec`. -/
theorem checkBuckets_of_fast {M : ℕ}
    {buckets : List AggBucket}
    {allPairs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : ((allPairs.map fun p ↦ (p.1, p.2.1)) == enumActivePairs) = true)
    (hbounds : checkBucketBounds M buckets = true)
    {bucketMetaDec : DecTrie (ℕ × ℕ × ℕ × ℕ)}
    (hmeta_list : bucketMetaDec.checkList (buckets.map fun b ↦ (b.c, b.na, b.nb, b.kc)) = true)
    (hpair_meta : checkPairMetaFast buckets.length bucketMetaDec allPairs = true)
    (hlen : allPairs.length ≤ 16000)
    {packedTarget : NatDecTrie}
    (hpacked_eq : (accumPackedBuckets allPairs).beq packedTarget = true)
    (hpacked_list : ((List.range buckets.length).zip buckets).all (fun (i, b) ↦ packedTarget.get i == packCounts b.cnt) = true) :
    checkBuckets M buckets allPairs = true := by
  simp only [checkBucketBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbounds
  obtain ⟨hB_le, hbuck_b⟩ := hbounds
  simp only [checkPairMetaFast, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpair_meta
  simp only [checkBuckets, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨hB_le, beq_iff_eq.mp hcov⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨hbIdx, hmeq⟩ := hpair_meta p hp
    refine ⟨hbIdx, ?_⟩
    have h212 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    have h1 := DecTrie.get_of_checkList hmeta_list p.2.2.2.2 (by simp; omega)
    have h2 := BinTrie.get_ofList (0, 0, 0, 0) 12 (buckets.map fun b ↦ (b.c, b.na, b.nb, b.kc))
      p.2.2.2.2 (by simp; omega) (by simp; omega)
    rw [h2, ← h1]; exact hmeq
  · intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [List.length_zip, List.length_range, min_self] at hi
    simp only [List.getElem_zip, List.getElem_range]
    have hbi := hbuck_b (buckets[i]) (List.getElem_mem hi)
    refine ⟨hbi.1, ?_⟩
    have hpair_lt : ∀ p ∈ allPairs, p.2.2.2.2 < 4096 := fun p hp ↦
      lt_of_lt_of_le (hpair_meta p hp).1 hB_le
    have hacc := accumPackedBuckets_get_eq allPairs (NatDecTrie.zero 4)
      (BinTrie.const BucketCounts.zero 12) (NatDecTrie.hasDepth_zero 4)
      (fun j _ ↦ by rw [NatDecTrie.get_zero, BinTrie.get_const, packCounts_zero])
      hpair_lt i (lt_of_lt_of_le hi hB_le)
    have hpeq := NatDecTrie.eq_of_beq hpacked_eq i
    rw [List.all_eq_true] at hpacked_list
    have hmem : (i, buckets[i]) ∈ (List.range buckets.length).zip buckets := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hi], ?_⟩
      simp [List.getElem_zip]
    have hpt : packedTarget.get i = packCounts (buckets[i]).cnt := by
      simpa using hpacked_list _ hmem
    have hpack_eq : packCounts ((accumBuckets allPairs).get i) = packCounts (buckets[i]).cnt := by
      unfold accumBuckets; rw [← hacc]; change (accumPackedBuckets allPairs).get i = _; rw [hpeq, hpt]
    exact packCounts_inj (bounded_accumBuckets_of_length_le hlen hpair_lt i (lt_of_lt_of_le hi hB_le)) hbi.2 hpack_eq

/-- Bridge lemma: deduce `checkIntervalFlows` from 18 individual `DecTrie`-checked mode flows! -/
theorem checkIntervalFlows_of_fast {M : ℕ} (hM : M ≤ 1000)
    (iw : IntervalWeights) (buckets : List AggBucket)
    (hbuck_ok : ∀ b ∈ buckets, b.c < M ∧ b.na ≤ 12 ∧ b.nb ≤ b.kc ∧ b.kc ≤ 6)
    (hasseEdges : List (ℕ × ℕ × ℕ)) (hhasse_le : hasseEdges.length ≤ 8192)
    (hhasse_lt : ∀ e ∈ hasseEdges, e.1 < M ∧ e.2.1 < M)
    (hasseDec : DecTrie (ℕ × ℕ))
    (hhasseDec : hasseDec.checkList (hasseEdges.map fun e ↦ (e.1, e.2.1)) = true)
    (dPolyDec : DecTrie (List ℤ))
    (hdPoly_eq : polyDecBeq (accumPolysDec iw buckets) dPolyDec = true)
    (negDModes : List IntDecTrie) (hnegD_len : negDModes.length = 18)
    (hnegD_depth : ∀ m (hm : m < 18), (negDModes[m]'(by omega)).HasDepth 3)
    (hnegD_ok : ∀ m (hm : m < 18), checkNegDMode M m dPolyDec (negDModes[m]'(by omega)) = true)
    (flowModes : List (List (ℕ × ℤ))) (hfm_len : flowModes.length = 18)
    (hfm_ok : ∀ m (hm : m < 18),
      checkSingleModeFlow hasseEdges.length hasseDec (negDModes[m]'(by omega)) (flowModes[m]'(by omega)) = true) :
    checkIntervalFlows M iw buckets hasseEdges.length
      (BinTrie.ofList (0, 0) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1))) flowModes = true := by
  simp only [checkIntervalFlows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨hfm_len, fun x hx ↦ ?_⟩
  rw [List.mem_iff_getElem] at hx
  obtain ⟨m, hm, rfl⟩ := hx
  simp only [List.length_zip, List.length_range, hfm_len, min_self] at hm
  simp only [List.getElem_zip, List.getElem_range]
  have hmode := hfm_ok m hm
  simp only [checkSingleModeFlow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmode
  obtain ⟨hf_ok, hnn⟩ := hmode
  refine ⟨fun e he ↦ by simp only [decide_eq_true_eq]; exact hf_ok e he, fun c hc ↦ ?_⟩
  have hcM : c < M := List.mem_range.mp hc
  simp only [decide_eq_true_eq]
  -- Relate dTrie.get c to -negD.get c
  have hd_eq : (buildModeTrie (accumBucketPolys iw buckets) m).get c =
      -((negDModes[m]'(by omega)).get c) := by
    have hnd := hnegD_ok m hm
    simp only [checkNegDMode, List.all_eq_true, beq_iff_eq] at hnd
    have hnd_c := hnd c hc
    have hpd_c := polyDecBeq_spec hdPoly_eq c
    have hacc := accumPolysDec_getD_eq iw m hm buckets (polyDecZero 3) (IntTrie.zero 10)
      (polyDecZero_hasDepth 3)
      (fun j _ ↦ by
        rw [polyDecZero_get, IntTrie.get_zero]
        refine ⟨by simp, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
        rfl)
      (fun b hb ↦ let h := hbuck_ok b hb; ⟨by omega, h.2⟩)
      c (by omega)
    rw [hnd_c, ← hpd_c]
    unfold accumPolysDec at hpd_c ⊢
    unfold buildModeTrie
    rw [← hacc]; ring
  -- Relate fTrie.get c to foldFlowDecTrie.get c - negD.get c
  have h213 : (2 : ℕ) ^ 13 = 8192 := by norm_num
  have h210 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have hhasse_eq : ∀ idx (hidx : idx < hasseEdges.length),
      (BinTrie.ofList (0, 0) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1))).get idx = hasseDec.get idx := by
    intro idx hidx
    rw [BinTrie.get_ofList (0, 0) 13 _ idx (by simpa [h213] using hhasse_le) (by simpa using hidx),
        DecTrie.get_of_checkList hhasseDec idx (by simp; exact hidx)]
  have hfl_bound : ∀ e ∈ flowModes[m]'(by omega),
      (hasseDec.get e.1).1 < 1000 ∧ (hasseDec.get e.1).2 < 1000 := by
    intro e he
    have hlt := (hf_ok e he).1
    rw [DecTrie.get_of_checkList hhasseDec e.1 (by simp; exact hlt), List.getElem_map]
    have hhe := hhasse_lt (hasseEdges[e.1]) (List.getElem_mem hlt)
    omega
  have hfold := get_foldFlowDecTrie hasseDec (flowModes[m]'(by omega))
    (negDModes[m]'(by omega)) (hnegD_depth m hm) hfl_bound c (by omega)
  have hnn_c := IntDecTrie.allNonneg_spec _ hnn c
  rw [hfold] at hnn_c
  -- Relate buildNetFlowTrie to the same sum
  let hasseBin : BinTrie (ℕ × ℕ) 13 := BinTrie.ofList ((0 : ℕ), (0 : ℕ)) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1))
  let edges := (flowModes[m]'(by omega)).map fun (idx, f) ↦
    let uv := hasseBin.get idx
    (uv.1, uv.2, f)
  have hedges_bound : ∀ e ∈ edges, e.1 < 2 ^ 10 ∧ e.2.1 < 2 ^ 10 := by
    intro e he
    rw [List.mem_map] at he
    obtain ⟨⟨idx, f⟩, hmem, rfl⟩ := he
    have hlt := (hf_ok (idx, f) hmem).1
    dsimp only [hasseBin]
    rw [hhasse_eq idx hlt]
    have hb := hfl_bound (idx, f) hmem
    dsimp only at hb
    rw [h210]; omega
  have hnf := get_buildNetFlowTrie (d := 10) edges hedges_bound (i := c) (by rw [h210]; omega)
  have hsum_eq :
      (edges.map fun e ↦ (if e.1 = c then e.2.2 else 0) - (if e.2.1 = c then e.2.2 else 0)).sum =
      ((flowModes[m]'(by omega)).map fun e ↦
        let uv := hasseDec.get e.1
        (if uv.1 = c then e.2 else 0) - (if uv.2 = c then e.2 else 0)).sum := by
    dsimp only [edges, hasseBin]
    rw [List.map_map]
    congr 1; apply List.map_congr_left; intro e he
    have hlt := (hf_ok e he).1
    simp only [Function.comp_apply, hhasse_eq e.1 hlt]
  rw [hd_eq, hnf, hsum_eq]
  linarith

end SquareSite.Upper.DiffSub
