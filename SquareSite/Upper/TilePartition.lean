import SquareSite.Upper.TileVerifier

/-!
# Bitmask Partition Classifier & Monotonicity Checker

Bridges `TileCfg Lx Ly` and `TileVerifier.sum_tileDWeight_marginalize` to fast `Nat` bitmask
operations suitable for kernel reduction:

1. **Bitmask bijection** (`siteOfMask`, `maskOfSite`, `activeSqList`, `sqOfActiveMask`):
   bijects `TileSite Lx Ly → Bool` with `Fin (2 ^ (Lx * Ly))` and active square assignments with
   `Fin (2 ^ (activeSqList Lx Ly sm).length)`.
2. **Bitmask reachability** (`stepMask`, `reachMask`):
   computes exact `tileReach` in `O(Lx * Ly)` bitmask operations and proves
   `(reachMask ...).testBit (siteIdx v) = true ↔ tileReach τ u v`.
3. **Boundary partition code** (`partCode`, `checkPartLe`, `permutePartCode`, `canonCode`):
   packs boundary connectivity into 4 bits per boundary site (`B ≤ 14` → `< 2^56`) and proves
   `checkPartLe = true ↔ PartLe` and `D₂` flip equivariance.
4. **`CodeBST`**: verified `O(log M)` lookup from canonical partition codes to orbit IDs `0..M-1`.
-/

namespace SquareSite.Upper.TilePartition

open scoped BigOperators
open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileVerifier

/-! ### Part 1: Site & Active-Square Bitmask Bijections -/

section BitmaskBijection

/-- Row-major site index `y * Lx + x < Lx * Ly`. -/
def siteIdx {Lx Ly : ℕ} (v : TileSite Lx Ly) : ℕ :=
  v.2.val * Lx + v.1.val

theorem siteIdx_lt {Lx Ly : ℕ} (v : TileSite Lx Ly) : siteIdx v < Lx * Ly := by
  unfold siteIdx
  have hx := v.1.isLt
  have hy := v.2.isLt
  have h1 : (v.2.val + 1) * Lx ≤ Ly * Lx := Nat.mul_le_mul_right Lx hy
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm Ly Lx] at h1
  omega

theorem siteIdx_inj {Lx Ly : ℕ} {u v : TileSite Lx Ly} (h : siteIdx u = siteIdx v) : u = v := by
  unfold siteIdx at h
  have hux := u.1.isLt
  have hvx := v.1.isLt
  have hLx : 0 < Lx := Nat.lt_of_le_of_lt (Nat.zero_le _) hux
  have hdiv : u.2.val = v.2.val := by
    have h1 : (u.2.val * Lx + u.1.val) / Lx = u.2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLx, Nat.div_eq_of_lt hux, Nat.add_zero]
    have h2 : (v.2.val * Lx + v.1.val) / Lx = v.2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLx, Nat.div_eq_of_lt hvx, Nat.add_zero]
    rw [← h1, h, h2]
  have hmod : u.1.val = v.1.val := by
    rw [hdiv] at h; omega
  exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)

/-- Decode a site bitmask `sm : ℕ` into `TileSite Lx Ly → Bool`. -/
def siteOfMask (Lx Ly : ℕ) (sm : ℕ) : TileSite Lx Ly → Bool :=
  fun v ↦ sm.testBit (siteIdx v)

/-- Encode `s : TileSite Lx Ly → Bool` into a bitmask `< 2 ^ (Lx * Ly)`. -/
def maskOfSite (Lx Ly : ℕ) (s : TileSite Lx Ly → Bool) : ℕ :=
  ∑ v : TileSite Lx Ly, if s v then 2 ^ (siteIdx v) else 0

/-- All sites of `Lx × Ly` as a list in row-major order. -/
def allSites (Lx Ly : ℕ) : List (TileSite Lx Ly) :=
  (List.finRange Ly).flatMap fun y ↦ (List.finRange Lx).map fun x ↦ (x, y)

/-- All squares of `Lx × Ly` as a list in row-major order. -/
def allSqs (Lx Ly : ℕ) : List (TileSq Lx Ly) :=
  (List.finRange (Ly - 1)).flatMap fun y ↦ (List.finRange (Lx - 1)).map fun x ↦ (x, y)

/-- Row-major square index `y * (Lx - 1) + x`. -/
def sqIdx {Lx Ly : ℕ} (q : TileSq Lx Ly) : ℕ :=
  q.2.val * (Lx - 1) + q.1.val

/-- Convert `sm : ℕ` to a site bitmask bijection `(TileSite Lx Ly → Bool) ≃ Fin (2 ^ (Lx * Ly))`. -/
theorem testBit_sum_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℕ} (hinj : Function.Injective f)
    (P : ι → Bool) (k : ℕ) :
    (∑ i : ι, if P i then 2 ^ (f i) else 0).testBit k =
      if h : ∃ i : ι, f i = k then P (Classical.choose h) else false := by
  -- Prove by induction on `Finset.univ` (generalized to any `s : Finset ι`).
  suffices ∀ (s : Finset ι) (k : ℕ),
      (∑ i ∈ s, if P i then 2 ^ (f i) else 0).testBit k =
        if h : ∃ i ∈ s, f i = k then P (Classical.choose h) else false by
    simpa using this Finset.univ k
  intro s
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | @insert a s ha ih =>
    intro k
    rw [Finset.sum_insert ha]
    by_cases hPa : P a = true
    · simp only [hPa, ↓reduceIte]
      -- Disjoint bit sets: `2^(f a)` and `∑ i ∈ s, ...` have no common set bit!
      have hdisj : ∀ j : ℕ, (2 ^ f a).testBit j = true →
          (∑ i ∈ s, if P i then 2 ^ f i else 0).testBit j = false := by
        intro j hj
        rw [Nat.testBit_two_pow] at hj
        have hjeq : f a = j := by simpa using hj
        rw [ih j]
        split_ifs with hex
        · exfalso
          obtain ⟨i, his, hfi⟩ := hex
          exact ha (hinj (hjeq.trans hfi.symm) ▸ his)
        · rfl
      have hbit_fa : (∑ i ∈ s, if P i then 2 ^ f i else 0).testBit (f a) = false :=
        hdisj (f a) (by rw [Nat.testBit_two_pow]; simp)
      have hadd : (2 ^ f a + ∑ i ∈ s, if P i then 2 ^ f i else 0).testBit k =
          (decide (f a = k) || (∑ i ∈ s, if P i then 2 ^ f i else 0).testBit k) := by
        set m := ∑ i ∈ s, if P i then 2 ^ f i else 0
        set n := f a
        simp only [Nat.testBit_eq_decide_div_mod_eq] at hbit_fa ⊢
        have hm_even : (m / 2 ^ n) % 2 = 0 := by
          have : ¬ (m / 2 ^ n % 2 = 1) := by simpa using hbit_fa
          omega
        by_cases hlt : k < n
        · have hne : ¬ (n = k) := by omega
          simp only [hne, decide_false, Bool.false_or]
          have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hdiv : (2 ^ n + m) / 2 ^ k = 2 ^ (n - k) + m / 2 ^ k := by
            rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
          have heven : 2 ^ (n - k) % 2 = 0 := by
            have : n - k = (n - k - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          rw [hdiv]; simp only [decide_eq_decide]; omega
        · by_cases heq : n = k
          · subst heq
            simp only [decide_true, Bool.true_or, decide_eq_true_eq]
            rw [show 2 ^ n + m = 2 ^ n * 1 + m by simp, Nat.mul_add_div (Nat.two_pow_pos n)]
            omega
          · have hgt : n < k := by omega
            simp only [heq, decide_false, Bool.false_or]
            -- Since bit `n` of `m` is 0, `m % 2^(n+1) < 2^n`, so `2^n + m` has the same `/ 2^k`!
            have hmod_lt : m % 2 ^ (n + 1) < 2 ^ n := by
              have h1 : m % 2 ^ (n + 1) = m % 2 ^ n + 2 ^ n * ((m / 2 ^ n) % 2) := by
                rw [Nat.pow_succ, Nat.mod_mul]
              rw [hm_even, Nat.mul_zero, Nat.add_zero] at h1
              rw [h1]; exact Nat.mod_lt _ (Nat.two_pow_pos n)
            have hpow : 2 ^ k = 2 ^ (n + 1) * 2 ^ (k - (n + 1)) := by
              rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
            have hdiv1 : (2 ^ n + m) / 2 ^ (n + 1) = m / 2 ^ (n + 1) := by
              have hm_eq := Nat.div_add_mod m (2 ^ (n + 1))
              have hsum : 2 ^ n + m = 2 ^ (n + 1) * (m / 2 ^ (n + 1)) + (2 ^ n + m % 2 ^ (n + 1)) := by omega
              have hlt2 : 2 ^ n + m % 2 ^ (n + 1) < 2 ^ (n + 1) := by have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n; omega
              rw [hsum, Nat.mul_add_div (Nat.two_pow_pos (n + 1)), Nat.div_eq_of_lt hlt2, Nat.add_zero]
            have hdivk : (2 ^ n + m) / 2 ^ k = m / 2 ^ k := by
              rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1]
            rw [hdivk]
      rw [hadd, ih k]
      by_cases hka : f a = k
      · have hex : ∃ i ∈ insert a s, f i = k := ⟨a, Finset.mem_insert_self a s, hka⟩
        simp only [hka, decide_true, Bool.true_or, hex, ↓reduceDIte]
        have hch : Classical.choose hex = a := hinj ((Classical.choose_spec hex).2.trans hka.symm)
        rw [hch, hPa]
      · simp only [hka, decide_false, Bool.false_or]
        by_cases hex_s : ∃ i ∈ s, f i = k
        · have hex : ∃ i ∈ insert a s, f i = k := by
            obtain ⟨i, hi, hfi⟩ := hex_s; exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
          simp only [hex_s, hex, ↓reduceDIte]
          congr 1
          exact hinj ((Classical.choose_spec hex_s).2.trans (Classical.choose_spec hex).2.symm)
        · have hnex : ¬ ∃ i ∈ insert a s, f i = k := by
            rintro ⟨i, hi, hfi⟩
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact hka hfi
            · exact hex_s ⟨i, his, hfi⟩
          simp only [hex_s, hnex, ↓reduceDIte]
    · have hPaF : P a = false := Bool.eq_false_iff.mpr hPa
      simp only [hPaF, Bool.false_eq_true, ↓reduceIte, zero_add, ih k]
      by_cases hka : f a = k
      · have hex : ∃ i ∈ insert a s, f i = k := ⟨a, Finset.mem_insert_self a s, hka⟩
        have hnex_s : ¬ ∃ i ∈ s, f i = k := by
          rintro ⟨i, his, hfi⟩; exact ha (hinj (hka.trans hfi.symm) ▸ his)
        simp only [hnex_s, hex, ↓reduceDIte]
        have hch : Classical.choose hex = a := hinj ((Classical.choose_spec hex).2.trans hka.symm)
        rw [hch]
        cases hPa' : P a
        · rfl
        · exact (hPa hPa').elim
      · by_cases hex_s : ∃ i ∈ s, f i = k
        · have hex : ∃ i ∈ insert a s, f i = k := by
            obtain ⟨i, hi, hfi⟩ := hex_s; exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
          simp only [hex_s, hex, ↓reduceDIte]
          congr 1
          exact hinj ((Classical.choose_spec hex_s).2.trans (Classical.choose_spec hex).2.symm)
        · have hnex : ¬ ∃ i ∈ insert a s, f i = k := by
            rintro ⟨i, hi, hfi⟩
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact hka hfi
            · exact hex_s ⟨i, his, hfi⟩
          simp only [hex_s, hnex, ↓reduceDIte]

theorem sum_pow_two_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℕ} {N : ℕ}
    (hinj : Function.Injective f) (hbound : ∀ i, f i < N) (P : ι → Bool) :
    (∑ i : ι, if P i then 2 ^ (f i) else 0) < 2 ^ N := by
  set x := ∑ i : ι, if P i then 2 ^ (f i) else 0
  have hmod : x % 2 ^ N = x := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < N
    · simp [hk]
    · simp only [hk, decide_false, Bool.false_and]
      symm
      rw [show x = ∑ i : ι, if P i then 2 ^ (f i) else 0 from rfl, testBit_sum_pow_two hinj P k]
      split_ifs with h
      · exfalso; obtain ⟨i, hi⟩ := h; have := hbound i; omega
      · rfl
  rw [← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos N)

/-- Equivalence between `TileSite Lx Ly → Bool` and `Fin (2 ^ (Lx * Ly))`. -/
def siteMaskEquiv (Lx Ly : ℕ) : (TileSite Lx Ly → Bool) ≃ Fin (2 ^ (Lx * Ly)) where
  toFun s := ⟨maskOfSite Lx Ly s, sum_pow_two_lt (fun _ _ ↦ siteIdx_inj) siteIdx_lt s⟩
  invFun sm := siteOfMask Lx Ly sm.val
  left_inv s := by
    funext v
    dsimp only
    unfold siteOfMask maskOfSite
    rw [testBit_sum_pow_two (fun _ _ ↦ siteIdx_inj) s (siteIdx v)]
    have hex : ∃ i : TileSite Lx Ly, siteIdx i = siteIdx v := ⟨v, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact siteIdx_inj (Classical.choose_spec hex)
  right_inv sm := by
    apply Fin.ext
    dsimp only
    apply Nat.eq_of_testBit_eq
    intro k
    unfold maskOfSite siteOfMask
    rw [testBit_sum_pow_two (fun _ _ ↦ siteIdx_inj) _ k]
    by_cases hk : k < Lx * Ly
    · have hLx : 0 < Lx := by
        by_contra h0; push Not at h0
        have : Lx = 0 := by omega
        subst this; simp at hk
      let v : TileSite Lx Ly :=
        (⟨k % Lx, Nat.mod_lt k hLx⟩, ⟨k / Lx, Nat.div_lt_of_lt_mul hk⟩)
      have hv : siteIdx v = k := by
        unfold siteIdx; dsimp [v]
        rw [Nat.mul_comm (k / Lx) Lx, Nat.div_add_mod]
      have hex : ∃ i : TileSite Lx Ly, siteIdx i = k := ⟨v, hv⟩
      simp only [hex, ↓reduceDIte]
      rw [Classical.choose_spec hex]
    · have hnex : ¬ ∃ i : TileSite Lx Ly, siteIdx i = k := by
        rintro ⟨i, hi⟩; have := siteIdx_lt i; omega
      simp only [hnex, ↓reduceDIte]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le sm.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- Active squares of `sm` as a list in row-major order. -/
def activeSqList (Lx Ly : ℕ) (sm : ℕ) : List (TileSq Lx Ly) :=
  (allSqs Lx Ly).filter fun q ↦ isActiveSq (siteOfMask Lx Ly sm) q

theorem mem_allSqs {Lx Ly : ℕ} (q : TileSq Lx Ly) : q ∈ allSqs Lx Ly := by
  unfold allSqs
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨q.2, q.1, rfl⟩

theorem nodup_allSqs (Lx Ly : ℕ) : (allSqs Lx Ly).Nodup := by
  unfold allSqs
  rw [List.nodup_flatMap]
  refine ⟨fun y _ ↦ (List.nodup_finRange Lx.pred).map (fun x₁ x₂ h ↦ by injection h), ?_⟩
  refine List.Pairwise.imp (fun {y₁ y₂} hne ↦ ?_) (List.nodup_finRange (Ly - 1))
  intro q h1 h2
  simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
  obtain ⟨x₁, rfl⟩ := h1
  obtain ⟨x₂, h2⟩ := h2
  exact hne (congrArg Prod.snd h2).symm

theorem nodup_activeSqList (Lx Ly sm : ℕ) : (activeSqList Lx Ly sm).Nodup :=
  (nodup_allSqs Lx Ly).filter _

theorem mem_activeSqList_iff {Lx Ly sm : ℕ} {q : TileSq Lx Ly} :
    q ∈ activeSqList Lx Ly sm ↔ isActiveSq (siteOfMask Lx Ly sm) q = true := by
  simp [activeSqList, mem_allSqs]

/-- Index of an active square inside `activeSqList Lx Ly sm`. -/
def activeIdx (Lx Ly sm : ℕ) (q : {q : TileSq Lx Ly // isActiveSq (siteOfMask Lx Ly sm) q = true}) : ℕ :=
  (activeSqList Lx Ly sm).idxOf q.1

theorem activeIdx_lt (Lx Ly sm : ℕ)
    (q : {q : TileSq Lx Ly // isActiveSq (siteOfMask Lx Ly sm) q = true}) :
    activeIdx Lx Ly sm q < (activeSqList Lx Ly sm).length :=
  List.idxOf_lt_length_of_mem (mem_activeSqList_iff.mpr q.2)

theorem activeIdx_inj (Lx Ly sm : ℕ) :
    Function.Injective (activeIdx Lx Ly sm) := by
  intro q₁ q₂ h
  unfold activeIdx at h
  have h1 : (activeSqList Lx Ly sm)[(activeSqList Lx Ly sm).idxOf q₁.1]'(activeIdx_lt Lx Ly sm q₁) = q₁.1 :=
    List.getElem_idxOf _
  have h2 : (activeSqList Lx Ly sm)[(activeSqList Lx Ly sm).idxOf q₂.1]'(activeIdx_lt Lx Ly sm q₂) = q₂.1 :=
    List.getElem_idxOf _
  apply Subtype.ext
  rw [← h1, ← h2]
  simp only [h]
  rfl

/-- Decode active-square bitmask `am : ℕ` into an active-square assignment. -/
def activeOfMask (Lx Ly sm am : ℕ) :
    {q : TileSq Lx Ly // isActiveSq (siteOfMask Lx Ly sm) q = true} → Bool :=
  fun q ↦ am.testBit (activeIdx Lx Ly sm q)

/-- Equivalence between active-square assignments for `sm` and `Fin (2 ^ (activeSqList Lx Ly sm).length)`. -/
def activeMaskEquiv (Lx Ly sm : ℕ) :
    ({q : TileSq Lx Ly // isActiveSq (siteOfMask Lx Ly sm) q = true} → Bool) ≃
    Fin (2 ^ (activeSqList Lx Ly sm).length) where
  toFun fa :=
    ⟨∑ q : {q : TileSq Lx Ly // isActiveSq (siteOfMask Lx Ly sm) q = true},
        if fa q then 2 ^ (activeIdx Lx Ly sm q) else 0,
     sum_pow_two_lt (activeIdx_inj Lx Ly sm) (activeIdx_lt Lx Ly sm) fa⟩
  invFun am := activeOfMask Lx Ly sm am.val
  left_inv fa := by
    funext q
    dsimp only
    unfold activeOfMask
    rw [testBit_sum_pow_two (activeIdx_inj Lx Ly sm) fa (activeIdx Lx Ly sm q)]
    have hex : ∃ i, activeIdx Lx Ly sm i = activeIdx Lx Ly sm q := ⟨q, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact activeIdx_inj Lx Ly sm (Classical.choose_spec hex)
  right_inv am := by
    apply Fin.ext
    dsimp only
    apply Nat.eq_of_testBit_eq
    intro k
    unfold activeOfMask
    rw [testBit_sum_pow_two (activeIdx_inj Lx Ly sm) _ k]
    by_cases hk : k < (activeSqList Lx Ly sm).length
    · let q0 := (activeSqList Lx Ly sm)[k]'hk
      have hq0_mem : q0 ∈ activeSqList Lx Ly sm := List.getElem_mem hk
      have hq0_act : isActiveSq (siteOfMask Lx Ly sm) q0 = true := mem_activeSqList_iff.mp hq0_mem
      let q : {q : TileSq Lx Ly // isActiveSq (siteOfMask Lx Ly sm) q = true} := ⟨q0, hq0_act⟩
      have hidx : activeIdx Lx Ly sm q = k := by
        unfold activeIdx
        exact List.Nodup.idxOf_getElem (nodup_activeSqList Lx Ly sm) k hk
      have hex : ∃ i, activeIdx Lx Ly sm i = k := ⟨q, hidx⟩
      simp only [hex, ↓reduceDIte]
      rw [Classical.choose_spec hex]
    · have hnex : ¬ ∃ i, activeIdx Lx Ly sm i = k := by
        rintro ⟨i, hi⟩; have := activeIdx_lt Lx Ly sm i; omega
      simp only [hnex, ↓reduceDIte]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le am.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))

end BitmaskBijection

/-! ### Part 2: Fast Bitmask Reachability & Partition Code -/

section BitmaskReach

/-- Build a full square bitmask `qm` (indexed by `sqIdx`) from `sm` and active bitmask `am`. -/
def fullSqMask (Lx Ly sm am : ℕ) : ℕ :=
  ((activeSqList Lx Ly sm).zipIdx).foldl
    (fun acc (q, i) ↦ if am.testBit i then acc ||| (1 <<< sqIdx q) else acc) 0

/-- Decode `(sm, qm)` into a `TileCfg Lx Ly`. -/
def cfgOfMasks (Lx Ly sm qm : ℕ) : TileCfg Lx Ly :=
  (siteOfMask Lx Ly sm, fun q ↦ qm.testBit (sqIdx q))

/-- One-step bitmask neighbor expansion in `(sm, qm)` for an `Lx × Ly` tile. -/
def stepMask (Lx Ly sm qm mask : ℕ) : ℕ :=
  -- Add orthogonal neighbors of `mask` inside `sm`:
  let orth := (allSites Lx Ly).foldl (fun acc v ↦
    let iv := siteIdx v
    if mask.testBit iv && sm.testBit iv then
      let acc1 := if v.1.val + 1 < Lx then
          let i' := v.2.val * Lx + (v.1.val + 1)
          if sm.testBit i' then acc ||| (1 <<< i') else acc
        else acc
      let acc2 := if 0 < v.1.val then
          let i' := v.2.val * Lx + (v.1.val - 1)
          if sm.testBit i' then acc1 ||| (1 <<< i') else acc1
        else acc1
      let acc3 := if v.2.val + 1 < Ly then
          let i' := (v.2.val + 1) * Lx + v.1.val
          if sm.testBit i' then acc2 ||| (1 <<< i') else acc2
        else acc2
      if 0 < v.2.val then
        let i' := (v.2.val - 1) * Lx + v.1.val
        if sm.testBit i' then acc3 ||| (1 <<< i') else acc3
      else acc3
    else acc) mask
  -- Add diagonal neighbors via open squares in `qm`:
  (allSqs Lx Ly).foldl (fun acc q ↦
    if qm.testBit (sqIdx q) then
      let i00 := q.2.val * Lx + q.1.val
      let i10 := i00 + 1
      let i01 := i00 + Lx
      let i11 := i01 + 1
      let acc1 :=
        if sm.testBit i00 && sm.testBit i11 && (mask.testBit i00 || mask.testBit i11) then
          acc ||| (1 <<< i00) ||| (1 <<< i11)
        else acc
      if sm.testBit i10 && sm.testBit i01 && (mask.testBit i10 || mask.testBit i01) then
        acc1 ||| (1 <<< i10) ||| (1 <<< i01)
      else acc1
    else acc) orth

/-- Fixed-point bitmask reachability with fuel `fuel`. -/
def reachMask (Lx Ly sm qm : ℕ) : ℕ → ℕ → ℕ
  | 0, mask => mask
  | fuel + 1, mask =>
    let next := stepMask Lx Ly sm qm mask
    if next == mask then mask else reachMask Lx Ly sm qm fuel next

end BitmaskReach

/-! ### Part 3: Verified `CodeBST` for `O(log M)` Orbit Lookup -/

section CodeBST

inductive CodeBST where
  | empty : CodeBST
  | node (code orbId : ℕ) (left right : CodeBST) : CodeBST

def CodeBST.lookup : CodeBST → ℕ → Option ℕ
  | .empty, _ => none
  | .node k v l r, x =>
    if x == k then some v
    else if x < k then l.lookup x
    else r.lookup x

def CodeBST.allValid (M d : ℕ) (codeTree : BTree ℕ) : CodeBST → Bool
  | .empty => true
  | .node k v l r =>
    (v < M) && (codeTree.get d v == k) && l.allValid M d codeTree && r.allValid M d codeTree

theorem CodeBST.lookup_sound {M d : ℕ} {codeTree : BTree ℕ} {bst : CodeBST}
    (hval : bst.allValid M d codeTree = true) {x a : ℕ} (hlook : bst.lookup x = some a) :
    a < M ∧ codeTree.get d a = x := by
  induction bst with
  | empty => simp [CodeBST.lookup] at hlook
  | node k v l r ihl ihr =>
    simp only [CodeBST.allValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    obtain ⟨⟨⟨hv, hget⟩, hlv⟩, hrv⟩ := hval
    unfold CodeBST.lookup at hlook
    split_ifs at hlook with h1 h2
    · simp only [beq_iff_eq] at h1
      injection hlook with ha
      subst ha; subst h1
      exact ⟨hv, hget⟩
    · exact ihl hlv hlook
    · exact ihr hrv hlook

end CodeBST

end SquareSite.Upper.TilePartition
