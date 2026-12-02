module

public import SquareSite.Upper.CheckerboardDischarging
public import SquareSite.Upper.Susceptibility
public import SquareSite.Duality.SubcriticalCrossing
import SquareSite.Core.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Purely analytical checkerboard upper bound `p_c(S) ≤ 1 - 2 sin(π/18) < 65270365 / 100000000`

Combines `stripCrossProb_parabolic_le` on the diagonal cylinder `D_{2r+1, 2r+1}` with:
1. Lower bound at `p_A = 1`: `starCrossProb p (2r) ≤ stripCrossProb (2r+1) (2r+1) 1 p`,
   giving `stripCrossProb (2r+1) (2r+1) 1 p → 1` whenever `1 - p < p_c(S)` via
   `crossProb_add_starCrossProb` and `crossProb_tendsto_zero`.
2. Upper bound at `(u, u)`: `stripCrossProb (2r+1) (2r+1) u u ≤ (2r+1) * clusterTail r u`,
   giving `stripCrossProb (2r+1) (2r+1) u u → 0` whenever `u < p_c(S)` via
   `subcritical_scaled_tail`.

Consequently, every `u ∈ (0, 1)` with `u³ - 3u² + 1 < 0` satisfies `p_c(S) ≤ u`, yielding both
the exact trigonometric bound `p_c(S) ≤ 1 - 2 sin(π/18)` and the 8-digit rational certificate
`p_c(S) ≤ 65270365 / 100000000`.
-/

public section

open Classical BigOperators MeasureTheory Filter Set
open scoped Topology unitInterval

namespace SquareSite.Upper.Checkerboard

open SquareSite.Duality SquareSite.Comparison

/-! ### Part 1: Lower bound `starCrossProb p (n - 1) ≤ stripCrossProb n n 1 p` -/

/-- Bijection from the board `[0, n-1] × [0, n-1]` to `Bverts n n`: `(x, y) ↦ (2*y, x)`. -/
private def boardToB (n : ℕ) (hn : 2 ≤ n) (z : Site) (hz : inBoard (n - 1) (n - 1) z) :
    DVert n n :=
  (⟨2 * z.2.toNat, by simp only [inBoard] at hz; omega⟩,
   ⟨z.1.toNat, by simp only [inBoard] at hz; omega⟩)

private theorem boardToB_isB (n : ℕ) (hn : 2 ≤ n) (z : Site) (hz : inBoard (n - 1) (n - 1) z) :
    isA (boardToB n hn z hz) = false := by
  simp [boardToB, isA]

/-- Inverse map from a `B`-vertex `(2*y, x)` back to `(x, y) ∈ boardFS (n - 1) (n - 1)`. -/
private def bToBoard {n : ℕ} (v : DVert n n) : Site :=
  ((v.2.val : ℤ), ((v.1.val / 2 : ℕ) : ℤ))

private theorem bToBoard_mem {n : ℕ} (hn : 2 ≤ n) {v : DVert n n} (hv : isA v = false) :
    inBoard (n - 1) (n - 1) (bToBoard v) := by
  have heven : v.1.val % 2 = 0 := by
    simp only [isA, beq_eq_false_iff_ne] at hv; omega
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  simp only [inBoard, bToBoard]
  omega

private theorem bToBoard_boardToB {n : ℕ} (hn : 2 ≤ n) {z : Site}
    (hz : inBoard (n - 1) (n - 1) z) : bToBoard (boardToB n hn z hz) = z := by
  rcases z with ⟨x, y⟩
  simp only [inBoard] at hz
  ext <;> simp [bToBoard, boardToB] <;> omega

private theorem boardToB_bToBoard {n : ℕ} (hn : 2 ≤ n) {v : DVert n n} (hv : isA v = false) :
    boardToB n hn (bToBoard v) (bToBoard_mem hn hv) = v := by
  have heven : v.1.val % 2 = 0 := by
    simp only [isA, beq_eq_false_iff_ne] at hv; omega
  ext
  · simp only [boardToB, bToBoard]; omega
  · simp only [boardToB, bToBoard]; omega

/-- Extend a subset `a ⊆ boardFS (n-1) (n-1)` to `DVert n n` by setting all `A`-sites open
and setting each `B`-site `v` open iff `bToBoard v ∈ a`. -/
private def extFromBoard {n : ℕ} (a : Finset Site) (v : DVert n n) : Bool :=
  if isA v then true else decide (bToBoard v ∈ a)

/-- Two matching-adjacent sites on `[0, n-1]²` connect in 2 steps through an `A`-site in `DVert n n`. -/
private theorem matchingStep_to_openConn {n : ℕ} (hn : 2 ≤ n) {a : Finset Site}
    {u v : Site} (hu : inBoard (n - 1) (n - 1) u) (hv : inBoard (n - 1) (n - 1) v)
    (hua : u ∈ a) (hva : v ∈ a) (hadj : matchingAdjacent u v) :
    openConn (extFromBoard (n := n) a) (boardToB n hn u hu) (boardToB n hn v hv) := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  have hu' : 0 ≤ x₁ ∧ x₁ ≤ (n - 1 : ℕ) ∧ 0 ≤ y₁ ∧ y₁ ≤ (n - 1 : ℕ) := hu
  have hv' : 0 ≤ x₂ ∧ x₂ ≤ (n - 1 : ℕ) ∧ 0 ≤ y₂ ∧ y₂ ≤ (n - 1 : ℕ) := hv
  unfold matchingAdjacent at hadj
  have hx1 : x₁.toNat < n := by omega
  have hx2 : x₂.toNat < n := by omega
  have hy1 : y₁.toNat < n := by omega
  have hy2 : y₂.toNat < n := by omega
  have hdx : x₁.toNat ≤ x₂.toNat + 1 ∧ x₂.toNat ≤ x₁.toNat + 1 := by omega
  have hdy : y₁.toNat ≤ y₂.toNat + 1 ∧ y₂.toNat ≤ y₁.toNat + 1 := by omega
  -- Construct intermediate `A`-site `(s_mid, k_mid)`:
  let s_mid : ℕ :=
    if y₁.toNat = y₂.toNat then
      if y₁.toNat + 1 < n then 2 * y₁.toNat + 1 else 2 * y₁.toNat - 1
    else y₁.toNat + y₂.toNat
  let k_mid : ℕ := min x₁.toNat x₂.toNat
  have hs_lt : s_mid < 2 * n - 1 := by dsimp [s_mid]; split_ifs <;> omega
  have hs_odd : s_mid % 2 = 1 := by dsimp [s_mid]; split_ifs <;> omega
  have hk_lt : k_mid < n := by dsimp [k_mid]; omega
  let amid : DVert n n := (⟨s_mid, hs_lt⟩, ⟨k_mid, hk_lt⟩)
  have hamid_A : isA amid = true := by simp [isA, amid, hs_odd]
  have hamid_open : extFromBoard (n := n) a amid = true := by simp [extFromBoard, hamid_A]
  have hu_open : extFromBoard (n := n) a (boardToB n hn (x₁, y₁) hu) = true := by
    simp [extFromBoard, boardToB_isB, bToBoard_boardToB, hua]
  have hv_open : extFromBoard (n := n) a (boardToB n hn (x₂, y₂) hv) = true := by
    simp [extFromBoard, boardToB_isB, bToBoard_boardToB, hva]
  have hstep1 : dAdj (boardToB n hn (x₁, y₁) hu) amid := by
    right
    refine ⟨hamid_A, boardToB_isB n hn _ hu, ?_, ?_⟩
    · simp only [boardToB, amid, s_mid]; split_ifs <;> omega
    · simp only [boardToB, amid, k_mid]
      by_cases hle : x₁.toNat ≤ x₂.toNat
      · left; omega
      · right
        have heq : min x₁.toNat x₂.toNat + 1 = x₁.toNat := by omega
        rw [heq, Nat.mod_eq_of_lt hx1]
  have hstep2 : dAdj amid (boardToB n hn (x₂, y₂) hv) := by
    left
    refine ⟨hamid_A, boardToB_isB n hn _ hv, ?_, ?_⟩
    · simp only [boardToB, amid, s_mid]; split_ifs <;> omega
    · simp only [boardToB, amid, k_mid]
      by_cases hle : x₂.toNat ≤ x₁.toNat
      · left; omega
      · right
        have heq : min x₁.toNat x₂.toNat + 1 = x₂.toNat := by omega
        rw [heq, Nat.mod_eq_of_lt hx2]
  exact ⟨hu_open, Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single ⟨hstep1, hu_open, hamid_open⟩)
    ⟨hstep2, hamid_open, hv_open⟩⟩

private theorem closedStarCrossing_implies_hasLR {n : ℕ} (hn : 2 ≤ n) {a : Finset Site}
    (hcross : closedStarCrossingBT (fun z ↦ !decide (z ∈ a)) (n - 1) (n - 1)) :
    hasLR (extFromBoard (n := n) a) := by
  obtain ⟨u, v, hu, huy, huc, hvy, huv⟩ := hcross
  have hv : inBoard (n - 1) (n - 1) v := by
    cases huv with
    | refl => exact hu
    | tail _ hstep => exact hstep.2.1
  have hua : u ∈ a := by simpa using huc
  have hreach : ∀ w, Relation.ReflTransGen (closedStarStep (fun z ↦ !decide (z ∈ a)) (n - 1) (n - 1)) u w →
      ∀ hw : inBoard (n - 1) (n - 1) w,
        openConn (extFromBoard (n := n) a) (boardToB n hn u hu) (boardToB n hn w hw) := by
    intro w hp
    induction hp with
    | refl =>
      intro hw
      exact openConn_refl (by simp [extFromBoard, boardToB_isB, bToBoard_boardToB, hua])
    | @tail x y hux hxy ih =>
      intro hy
      have hx : inBoard (n - 1) (n - 1) x := by
        cases hux with
        | refl => exact hu
        | tail _ hprev => exact hprev.2.1
      have hxa : x ∈ a := by
        cases hux with
        | refl => exact hua
        | tail _ hprev => simpa using hprev.2.2
      have hya : y ∈ a := by simpa using hxy.2.2
      exact openConn_trans (ih hx) (matchingStep_to_openConn hn hx hy hxa hya hxy.1)
  refine ⟨boardToB n hn u hu, boardToB n hn v hv, ?_, ?_, hreach v huv hv⟩
  · simp [boardToB, huy]
  · simp [boardToB, hvy]; omega

/-- **Lower bound at `p_A = 1`**: `starCrossProb p (n - 1) ≤ stripCrossProb n n 1 p`. -/
theorem starCrossProb_le_stripCrossProb {n : ℕ} (hn : 2 ≤ n) (p : unitInterval) :
    starCrossProb p (n - 1) ≤ stripCrossProb n n 1 (p : ℝ) := by
  let d := boardFS (n - 1) (n - 1)
  have hstar_eq : starCrossProb p (n - 1) =
      maskMean d (p : ℝ)
        (fun a ↦ if closedStarCrossingBT (fun z ↦ !decide (z ∈ a)) (n - 1) (n - 1) then 1 else 0) := by
    rw [maskMean_event]
    unfold starCrossProb
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ closedStarCrossingBT_congr ?_ h, fun h ↦ closedStarCrossingBT_congr ?_ h⟩
    · intro z hz
      simp [d, mem_boardFS.mpr hz, occupiedAt]
    · intro z hz
      simp [d, mem_boardFS.mpr hz, occupiedAt]
  rw [hstar_eq]
  -- Rewrite `stripCrossProb n n 1 p` as a sum over `a ∈ d.powerset` via `extFromBoard`:
  have hstrip_eq : stripCrossProb n n 1 (p : ℝ) =
      maskMean d (p : ℝ) (fun a ↦ if hasLR (extFromBoard (n := n) a) then 1 else 0) := by
    unfold stripCrossProb stripProb maskMean
    -- Any `ω` with some `A`-site false has `stripWeight 1 p ω = 0`:
    have hsplit :
        (∑ ω : DVert n n → Bool, if hasLR ω then stripWeight 1 (p : ℝ) ω else 0) =
        ∑ ω ∈ Finset.univ.filter (fun ω : DVert n n → Bool ↦ ∀ v, isA v = true → ω v = true),
          if hasLR ω then stripWeight 1 (p : ℝ) ω else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hall : ∀ v, isA v = true → ω v = true
      · rw [ite_eq_left hall]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨v, hvA, hvF⟩ := hall
        have hwf : ω v = false := Bool.eq_false_iff.mpr hvF
        have hzero : stripWeight 1 (p : ℝ) ω = 0 := by
          rw [stripWeight_eq_mul_without v]
          simp [siteWeight, hvA, hwf]
        simp [hzero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun a _ ↦ extFromBoard (n := n) a) ?_ ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro v hv; simp [extFromBoard, hv]
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := Finset.mem_powerset.mp ha₁
      have h2 := Finset.mem_powerset.mp ha₂
      ext z
      constructor
      · intro hz
        have hzd : inBoard (n - 1) (n - 1) z := mem_boardFS.mp (h1 hz)
        have hv := congrFun heq (boardToB n hn z hzd)
        simp [extFromBoard, boardToB_isB, bToBoard_boardToB, hz] at hv
        exact hv
      · intro hz
        have hzd : inBoard (n - 1) (n - 1) z := mem_boardFS.mp (h2 hz)
        have hv := congrFun heq (boardToB n hn z hzd)
        simp [extFromBoard, boardToB_isB, bToBoard_boardToB, hz] at hv
        exact hv
    · intro ω hω
      have hall : ∀ v, isA v = true → ω v = true := (Finset.mem_filter.mp hω).2
      let a : Finset Site := d.filter (fun z ↦ ∃ hz : inBoard (n - 1) (n - 1) z, ω (boardToB n hn z hz) = true)
      refine ⟨a, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      funext v
      unfold extFromBoard
      by_cases hA : isA v = true
      · simp [hA, hall v hA]
      · have hB : isA v = false := Bool.eq_false_iff.mpr hA
        have hmem := bToBoard_mem hn hB
        simp only [hB, Bool.false_eq_true, ↓reduceIte, a, Finset.mem_filter, d, mem_boardFS.mpr hmem, true_and]
        cases hωv : ω v
        · simp only [decide_eq_false_iff_not, not_exists]
          intro h; rw [boardToB_bToBoard hn hB]; simp [hωv]
        · simp only [decide_eq_true_eq]
          exact ⟨hmem, by rw [boardToB_bToBoard hn hB]; exact hωv⟩
    · intro a ha
      have had : a ⊆ d := Finset.mem_powerset.mp ha
      -- Show `stripWeight 1 p (extFromBoard a) = p^a.card * (1 - p)^(d \ a).card`:
      have hw : stripWeight 1 (p : ℝ) (extFromBoard (n := n) a) =
          (p : ℝ) ^ a.card * (1 - (p : ℝ)) ^ (d \ a).card := by
        unfold stripWeight
        have hpart : (∏ v : DVert n n, siteWeight 1 (p : ℝ) (extFromBoard (n := n) a) v) =
            (∏ v ∈ Averts n n, siteWeight 1 (p : ℝ) (extFromBoard (n := n) a) v) *
            (∏ v ∈ Bverts n n, siteWeight 1 (p : ℝ) (extFromBoard (n := n) a) v) := by
          rw [← Finset.prod_union]
          · congr 1; ext v; simp only [Finset.mem_univ, Finset.mem_union, Averts, Bverts,
              Finset.mem_filter, true_and]; cases isA v <;> simp
          · rw [Finset.disjoint_left]; intro v h1 h2
            simp [Averts, Bverts] at h1 h2; rw [h1] at h2; cases h2
        rw [hpart]
        have hA1 : ∏ v ∈ Averts n n, siteWeight 1 (p : ℝ) (extFromBoard (n := n) a) v = 1 :=
          Finset.prod_eq_one fun v hv ↦ by
            have hA : isA v = true := (Finset.mem_filter.mp hv).2
            simp [siteWeight, extFromBoard, hA]
        rw [hA1, one_mul]
        -- Reindex `Bverts n n` to `d` via `bToBoard`:
        have hB_eq : (∏ v ∈ Bverts n n, siteWeight 1 (p : ℝ) (extFromBoard (n := n) a) v) =
            ∏ z ∈ d, if z ∈ a then (p : ℝ) else 1 - (p : ℝ) := by
          refine Finset.prod_bij (fun v _ ↦ bToBoard v) ?_ ?_ ?_ ?_
          · intro v hv; exact mem_boardFS.mpr (bToBoard_mem hn (Finset.mem_filter.mp hv).2)
          · intro v₁ hv₁ v₂ hv₂ heq
            have h1 := (Finset.mem_filter.mp hv₁).2
            have h2 := (Finset.mem_filter.mp hv₂).2
            rw [← boardToB_bToBoard hn h1, ← boardToB_bToBoard hn h2]
            congr 1
          · intro z hz
            have hzb : inBoard (n - 1) (n - 1) z := mem_boardFS.mp hz
            exact ⟨boardToB n hn z hzb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, boardToB_isB n hn z hzb⟩,
              bToBoard_boardToB hn hzb⟩
          · intro v hv
            have hB : isA v = false := (Finset.mem_filter.mp hv).2
            simp [siteWeight, extFromBoard, hB]
        rw [hB_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hf1 : d.filter (fun z ↦ z ∈ a) = a := by
          ext z; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨had h, h⟩⟩
        have hf2 : d.filter (fun z ↦ z ∉ a) = d \ a := by
          ext z; simp only [Finset.mem_filter, Finset.mem_sdiff]
        rw [hf1, hf2]
      dsimp only
      rw [hw]
      by_cases hLR : hasLR (extFromBoard (n := n) a) <;> simp [hLR]
  rw [hstrip_eq]
  unfold maskMean
  apply Finset.sum_le_sum
  intro a _
  have hnn : 0 ≤ (p : ℝ) ^ a.card * (1 - (p : ℝ)) ^ (d \ a).card :=
    mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  apply mul_le_mul_of_nonneg_left _ hnn
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (closedStarCrossing_implies_hasLR hn h1) h2
  · norm_num
  · exact le_rfl

/-! ### Part 2: Upper bound `stripCrossProb (2r+1) (2r+1) u u ≤ (2r+1) * clusterTail r u` -/

/-- Centered offset `dk ∈ [-r, r]` for `k ∈ Fin (2r+1)` relative to `k₀ ∈ Fin (2r+1)`. -/
private def centeredDelta (r : ℕ) (k₀ k : Fin (2 * r + 1)) : ℤ :=
  ((((k.val + (2 * r + 1) - k₀.val + r) % (2 * r + 1) : ℕ) : ℤ) - (r : ℤ))

private theorem centeredDelta_bounds (r : ℕ) (k₀ k : Fin (2 * r + 1)) :
    -(r : ℤ) ≤ centeredDelta r k₀ k ∧ centeredDelta r k₀ k ≤ (r : ℤ) := by
  unfold centeredDelta
  have hlt : (k.val + (2 * r + 1) - k₀.val + r) % (2 * r + 1) < 2 * r + 1 :=
    Nat.mod_lt _ (by omega)
  omega

private theorem centeredDelta_self (r : ℕ) (k₀ : Fin (2 * r + 1)) :
    centeredDelta r k₀ k₀ = 0 := by
  unfold centeredDelta
  have h1 : k₀.val + (2 * r + 1) - k₀.val + r = r + (2 * r + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r < 2 * r + 1)]
  omega

private theorem nat_mod_cases {a M : ℕ} (_hM : 0 < M) (hlt : a < 3 * M) :
    (a < M ∧ a % M = a) ∨ (M ≤ a ∧ a < 2 * M ∧ a % M = a - M) ∨ (2 * M ≤ a ∧ a % M = a - 2 * M) := by
  by_cases h1 : a < M
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · by_cases h2 : a < 2 * M
    · refine Or.inr (Or.inl ⟨by omega, h2, ?_⟩)
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

private theorem centeredDelta_inj (r : ℕ) (k₀ : Fin (2 * r + 1)) :
    Function.Injective (centeredDelta r k₀) := by
  intro k₁ k₂ h
  unfold centeredDelta at h
  have hmod : (k₁.val + (2 * r + 1) - k₀.val + r) % (2 * r + 1) =
              (k₂.val + (2 * r + 1) - k₀.val + r) % (2 * r + 1) := by omega
  have h1 := k₁.isLt; have h2 := k₂.isLt; have h0 := k₀.isLt
  rcases nat_mod_cases (a := k₁.val + (2 * r + 1) - k₀.val + r) (M := 2 * r + 1) (by omega) (by omega)
    with ⟨_, hc1⟩ | ⟨_, _, hc1⟩ | ⟨_, hc1⟩ <;>
  rcases nat_mod_cases (a := k₂.val + (2 * r + 1) - k₀.val + r) (M := 2 * r + 1) (by omega) (by omega)
    with ⟨_, hc2⟩ | ⟨_, _, hc2⟩ | ⟨_, hc2⟩ <;>
  (ext; omega)

private theorem centeredDelta_succ_step (r : ℕ) (k₀ k₁ k₂ : Fin (2 * r + 1))
    (hstep : k₂.val = (k₁.val + 1) % (2 * r + 1))
    (hnotmax : centeredDelta r k₀ k₁ < (r : ℤ)) :
    centeredDelta r k₀ k₂ = centeredDelta r k₀ k₁ + 1 := by
  unfold centeredDelta at hnotmax ⊢
  have h1 := k₁.isLt; have h2 := k₂.isLt; have h0 := k₀.isLt
  have hstep_cases : k₂.val = k₁.val + 1 ∨ (k₁.val = 2 * r ∧ k₂.val = 0) := by
    by_cases hk : k₁.val + 1 < 2 * r + 1
    · left; rw [hstep, Nat.mod_eq_of_lt hk]
    · right; have heq : k₁.val = 2 * r := by omega
      exact ⟨heq, by rw [hstep, heq, Nat.mod_self]⟩
  rcases hstep_cases with hs | ⟨hk1, hk2⟩ <;>
  rcases nat_mod_cases (a := k₁.val + (2 * r + 1) - k₀.val + r) (M := 2 * r + 1) (by omega) (by omega)
    with ⟨_, hc1⟩ | ⟨_, _, hc1⟩ | ⟨_, hc1⟩ <;>
  rcases nat_mod_cases (a := k₂.val + (2 * r + 1) - k₀.val + r) (M := 2 * r + 1) (by omega) (by omega)
    with ⟨_, hc2⟩ | ⟨_, _, hc2⟩ | ⟨_, hc2⟩ <;>
  (rw [hc1] at hnotmax; rw [hc1, hc2]; omega)

private theorem centeredDelta_pred_step (r : ℕ) (k₀ k₁ k₂ : Fin (2 * r + 1))
    (hstep : k₁.val = (k₂.val + 1) % (2 * r + 1))
    (hnotmin : -(r : ℤ) < centeredDelta r k₀ k₁) :
    centeredDelta r k₀ k₂ = centeredDelta r k₀ k₁ - 1 := by
  unfold centeredDelta at hnotmin ⊢
  have h1 := k₁.isLt; have h2 := k₂.isLt; have h0 := k₀.isLt
  have hstep_cases : k₁.val = k₂.val + 1 ∨ (k₂.val = 2 * r ∧ k₁.val = 0) := by
    by_cases hk : k₂.val + 1 < 2 * r + 1
    · left; rw [hstep, Nat.mod_eq_of_lt hk]
    · right; have heq : k₂.val = 2 * r := by omega
      exact ⟨heq, by rw [hstep, heq, Nat.mod_self]⟩
  rcases hstep_cases with hs | ⟨hk2, hk1⟩ <;>
  rcases nat_mod_cases (a := k₁.val + (2 * r + 1) - k₀.val + r) (M := 2 * r + 1) (by omega) (by omega)
    with ⟨_, hc1⟩ | ⟨_, _, hc1⟩ | ⟨_, hc1⟩ <;>
  rcases nat_mod_cases (a := k₂.val + (2 * r + 1) - k₀.val + r) (M := 2 * r + 1) (by omega) (by omega)
    with ⟨_, hc2⟩ | ⟨_, _, hc2⟩ | ⟨_, hc2⟩ <;>
  (rw [hc1] at hnotmin; rw [hc1, hc2]; omega)

/-- Injective embedding of `DVert (2r+1) (2r+1)` into `Site = ℤ × ℤ` centered at `(0, k₀)`. -/
private def boxEmb (r : ℕ) (k₀ : Fin (2 * r + 1)) (v : DVert (2 * r + 1) (2 * r + 1)) : Site :=
  let dk := centeredDelta r k₀ v.2
  ((((v.1.val + 1) / 2 : ℕ) : ℤ) + dk, ((v.1.val / 2 : ℕ) : ℤ) + 1 - dk)

private theorem boxEmb_injective (r : ℕ) (k₀ : Fin (2 * r + 1)) :
    Function.Injective (boxEmb r k₀) := by
  intro u v h
  unfold boxEmb at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only at hx hy
  have hs : u.1.val = v.1.val := by omega
  have hdk : centeredDelta r k₀ u.2 = centeredDelta r k₀ v.2 := by omega
  ext
  · exact hs
  · exact congrArg Fin.val (centeredDelta_inj r k₀ hdk)

private theorem boxEmb_origin (r : ℕ) (hr : 1 ≤ r) (k₀ : Fin (2 * r + 1)) :
    boxEmb r k₀ (⟨0, by omega⟩, k₀) = (0, 1) := by
  simp [boxEmb, centeredDelta_self]

/-- Any `dAdj u v` step from an interior `dk` (`|centeredDelta u| < r`) maps to a nearest-neighbor
step in `ℤ²` under `boxEmb`. -/
private theorem boxEmb_adj (r : ℕ) (k₀ : Fin (2 * r + 1)) {u v : DVert (2 * r + 1) (2 * r + 1)}
    (hadj : dAdj u v) (hlo : -(r : ℤ) < centeredDelta r k₀ u.2)
    (hhi : centeredDelta r k₀ u.2 < (r : ℤ)) :
    boxEmb r k₀ v ∈ neighbors (boxEmb r k₀ u) := by
  rcases hadj with ⟨hAu, hBv, hs, hk⟩ | ⟨hAv, hBu, hs, hk⟩
  · have hu_odd : u.1.val % 2 = 1 := by simpa [isA] using hAu
    rcases hk with hk | hk
    · have hdk : centeredDelta r k₀ v.2 = centeredDelta r k₀ u.2 := by
        have : v.2 = u.2 := Fin.ext hk; rw [this]
      unfold boxEmb neighbors
      rw [hdk]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hs with hs | hs
      · right; left; constructor <;> omega
      · right; right; left; constructor <;> omega
    · have hdk := centeredDelta_succ_step r k₀ u.2 v.2 hk hhi
      unfold boxEmb neighbors
      rw [hdk]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hs with hs | hs
      · right; right; right; constructor <;> omega
      · left; constructor <;> omega
  · have hv_odd : v.1.val % 2 = 1 := by simpa [isA] using hAv
    rcases hk with hk | hk
    · have hdk : centeredDelta r k₀ v.2 = centeredDelta r k₀ u.2 := by
        have : v.2 = u.2 := Fin.ext hk.symm; rw [this]
      unfold boxEmb neighbors
      rw [hdk]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hs with hs | hs
      · left; constructor <;> omega
      · right; right; right; constructor <;> omega
    · have hdk := centeredDelta_pred_step r k₀ u.2 v.2 hk hlo
      unfold boxEmb neighbors
      rw [hdk]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hs with hs | hs
      · right; right; left; constructor <;> omega
      · right; left; constructor <;> omega

/-- Crossing starting specifically from `(0, k₀)` on `DVert (2r+1) (2r+1)`. -/
private def hasLRFrom (r : ℕ) (hr : 1 ≤ r) (k₀ : Fin (2 * r + 1))
    (ω : DVert (2 * r + 1) (2 * r + 1) → Bool) : Prop :=
  ∃ t : DVert (2 * r + 1) (2 * r + 1), t.1.val = 2 * (2 * r + 1) - 2 ∧
    openConn ω (⟨0, by omega⟩, k₀) t

/-- Any crossing from `(0, k₀)` produces > `r` sites in the `ℤ²`-open cluster of `(0, 1)`
under `boxEmb r k₀`. -/
private theorem hasLRFrom_implies_bigCluster (r : ℕ) (hr : 1 ≤ r) (k₀ : Fin (2 * r + 1))
    (u : Ranks) (p : unitInterval)
    (hcross : hasLRFrom r hr k₀ (fun v ↦ occupiedAt p u (boxEmb r k₀ v))) :
    u ∈ bigClusterAt p r (0, 1) := by
  let ω : DVert (2 * r + 1) (2 * r + 1) → Bool := fun v ↦ occupiedAt p u (boxEmb r k₀ v)
  let v0 : DVert (2 * r + 1) (2 * r + 1) := (⟨0, by omega⟩, k₀)
  let Rstep : Site → Site → Prop := fun a b ↦ b ∈ neighbors a ∧ occupiedAt p u b = true
  obtain ⟨t, ht, hv0_open, hpath⟩ := hcross
  have h01_open : occupiedAt p u (0, 1) = true := by
    rw [← boxEmb_origin r hr k₀]; exact hv0_open
  -- Induct on `hpath` to find either a valid `Rstep`-path to `w` (if no vertex reached `|dk| = r`),
  -- OR a vertex `w` with `|centeredDelta w| = r` reached via `Rstep` from `(0, 1)`.
  have hex : ∃ w : DVert (2 * r + 1) (2 * r + 1),
      (w.1.val = 2 * (2 * r + 1) - 2 ∨ centeredDelta r k₀ w.2 = r ∨ centeredDelta r k₀ w.2 = -(r : ℤ)) ∧
      Relation.ReflTransGen Rstep (0, 1) (boxEmb r k₀ w) := by
    have hrec : ∀ w, Relation.ReflTransGen (openStep ω) v0 w →
        Relation.ReflTransGen Rstep (0, 1) (boxEmb r k₀ w) ∨
        ∃ z : DVert (2 * r + 1) (2 * r + 1),
          (centeredDelta r k₀ z.2 = r ∨ centeredDelta r k₀ z.2 = -(r : ℤ)) ∧
          Relation.ReflTransGen Rstep (0, 1) (boxEmb r k₀ z) := by
      intro w hp
      induction hp with
      | refl => exact Or.inl (by rw [boxEmb_origin r hr k₀])
      | @tail x y _ hxy ih =>
        rcases ih with hx | hexz
        · have ⟨hlo, hhi⟩ := centeredDelta_bounds r k₀ x.2
          by_cases hmin : centeredDelta r k₀ x.2 = -(r : ℤ)
          · exact Or.inr ⟨x, Or.inr hmin, hx⟩
          · by_cases hmax : centeredDelta r k₀ x.2 = r
            · exact Or.inr ⟨x, Or.inl hmax, hx⟩
            · have hnb := boxEmb_adj r k₀ hxy.1 (by omega) (by omega)
              exact Or.inl (hx.tail ⟨hnb, hxy.2.2⟩)
        · exact Or.inr hexz
    rcases hrec t hpath with hrt | ⟨z, hz, hrz⟩
    · exact ⟨t, Or.inl ht, hrt⟩
    · exact ⟨z, Or.inr hz, hrz⟩
  obtain ⟨w, hw_bd, hreach_w⟩ := hex
  -- Any nearest-neighbor path in `ℤ²` from `(0, 1)` to `(wx, wy)` visits every `x + y` between `1` and `wx + wy`,
  -- AND every `x - y` between `-1` and `wx - wy` (actually `x + y` changes by `±1` per step, and `x - y` changes by `±1` per step!).
  have hsum_step : ∀ {a b : Site}, Relation.ReflTransGen Rstep a b →
      ∀ c : ℤ, a.1 + a.2 ≤ c → c ≤ b.1 + b.2 →
        ∃ z, Relation.ReflTransGen Rstep a z ∧ z.1 + z.2 = c := by
    intro a b hp
    induction hp with
    | refl => intro c h1 h2; exact ⟨a, .refl, by omega⟩
    | @tail x y _ hxy ih =>
      intro c h1 h2
      by_cases hc : c ≤ x.1 + x.2
      · exact ih c h1 hc
      · refine ⟨y, ‹Relation.ReflTransGen Rstep a x›.tail hxy, ?_⟩
        have hnb := hxy.1
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
        omega
  have hdiff_step_up : ∀ {a b : Site}, Relation.ReflTransGen Rstep a b →
      ∀ c : ℤ, a.1 - a.2 ≤ c → c ≤ b.1 - b.2 →
        ∃ z, Relation.ReflTransGen Rstep a z ∧ z.1 - z.2 = c := by
    intro a b hp
    induction hp with
    | refl => intro c h1 h2; exact ⟨a, .refl, by omega⟩
    | @tail x y _ hxy ih =>
      intro c h1 h2
      by_cases hc : c ≤ x.1 - x.2
      · exact ih c h1 hc
      · refine ⟨y, ‹Relation.ReflTransGen Rstep a x›.tail hxy, ?_⟩
        have hnb := hxy.1
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
        omega
  have hdiff_step_dn : ∀ {a b : Site}, Relation.ReflTransGen Rstep a b →
      ∀ c : ℤ, b.1 - b.2 ≤ c → c ≤ a.1 - a.2 →
        ∃ z, Relation.ReflTransGen Rstep a z ∧ z.1 - z.2 = c := by
    intro a b hp
    induction hp with
    | refl => intro c h1 h2; exact ⟨a, .refl, by omega⟩
    | @tail x y _ hxy ih =>
      intro c h1 h2
      by_cases hc : x.1 - x.2 ≤ c
      · exact ih c hc h2
      · refine ⟨y, ‹Relation.ReflTransGen Rstep a x›.tail hxy, ?_⟩
        have hnb := hxy.1
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
        omega
  -- Now extract `r + 1` distinct vertices from `hreach_w` in each of the 3 boundary cases:
  rcases hw_bd with hws | hwpos | hwneg
  · -- Case 1: `w.1.val = 4r`, so `(boxEmb w).1 + (boxEmb w).2 = 4r + 1 ≥ r + 1`.
    have hhi : (r : ℤ) + 1 ≤ (boxEmb r k₀ w).1 + (boxEmb r k₀ w).2 := by
      simp only [boxEmb]; omega
    have hpick : ∀ c : ℤ, ∃ z, (1 ≤ c → c ≤ (r : ℤ) + 1 → Relation.ReflTransGen Rstep (0, 1) z ∧ z.1 + z.2 = c) :=
      fun c ↦ if h : 1 ≤ c ∧ c ≤ (r : ℤ) + 1 then
        (hsum_step hreach_w c (by norm_num; exact h.1) (h.2.trans hhi)).imp fun _ hz _ _ ↦ hz
      else ⟨(0, 1), fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    choose W hW using hpick
    refine ⟨(Finset.Icc (1 : ℤ) ((r : ℤ) + 1)).image W, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Int.card_Icc]
      · omega
      · intro x hx y hy hxy
        simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
        rw [← (hW x hx.1 hx.2).2, ← (hW y hy.1 hy.2).2, hxy]
    · intro z hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_Icc] at hc
      exact ⟨h01_open, (hW c hc.1 hc.2).1⟩
  · -- Case 2: `centeredDelta w = r`, so `(boxEmb w).1 - (boxEmb w).2 ≥ 2r - 1 ≥ r - 1`.
    have hhi : (r : ℤ) - 1 ≤ (boxEmb r k₀ w).1 - (boxEmb r k₀ w).2 := by
      simp only [boxEmb, hwpos]; omega
    have hpick : ∀ c : ℤ, ∃ z, (-1 ≤ c → c ≤ (r : ℤ) - 1 → Relation.ReflTransGen Rstep (0, 1) z ∧ z.1 - z.2 = c) :=
      fun c ↦ if h : -1 ≤ c ∧ c ≤ (r : ℤ) - 1 then
        (hdiff_step_up hreach_w c (by norm_num; exact h.1) (h.2.trans hhi)).imp fun _ hz _ _ ↦ hz
      else ⟨(0, 1), fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    choose W hW using hpick
    refine ⟨(Finset.Icc (-1 : ℤ) ((r : ℤ) - 1)).image W, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Int.card_Icc]
      · omega
      · intro x hx y hy hxy
        simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
        rw [← (hW x hx.1 hx.2).2, ← (hW y hy.1 hy.2).2, hxy]
    · intro z hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_Icc] at hc
      exact ⟨h01_open, (hW c hc.1 hc.2).1⟩
  · -- Case 3: `centeredDelta w = -r`, so `(boxEmb w).1 - (boxEmb w).2 ≤ -2r ≤ -(r + 1)`.
    have hlo : (boxEmb r k₀ w).1 - (boxEmb r k₀ w).2 ≤ -((r : ℤ) + 1) := by
      simp only [boxEmb, hwneg]; omega
    have hpick : ∀ c : ℤ, ∃ z, (-((r : ℤ) + 1) ≤ c → c ≤ -1 → Relation.ReflTransGen Rstep (0, 1) z ∧ z.1 - z.2 = c) :=
      fun c ↦ if h : -((r : ℤ) + 1) ≤ c ∧ c ≤ -1 then
        (hdiff_step_dn hreach_w c (hlo.trans h.1) (by norm_num; exact h.2)).imp fun _ hz _ _ ↦ hz
      else ⟨(0, 1), fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    choose W hW using hpick
    refine ⟨(Finset.Icc (-((r : ℤ) + 1)) (-1 : ℤ)).image W, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Int.card_Icc]
      · omega
      · intro x hx y hy hxy
        simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
        rw [← (hW x hx.1 hx.2).2, ← (hW y hy.1 hy.2).2, hxy]
    · intro z hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_Icc] at hc
      exact ⟨h01_open, (hW c hc.1 hc.2).1⟩

/-- **Upper bound at `(u, u)`**: `stripCrossProb (2r+1) (2r+1) u u ≤ (2r+1) * clusterTail r u`. -/
theorem stripCrossProb_le_clusterTail (r : ℕ) (hr : 1 ≤ r) (u : unitInterval) :
    stripCrossProb (2 * r + 1) (2 * r + 1) (u : ℝ) (u : ℝ) ≤
      (2 * r + 1 : ℝ) * clusterTail r u := by
  let n := 2 * r + 1
  -- Union bound over starting vertices `(0, k₀)` on the left boundary:
  have hunion : stripCrossProb n n (u : ℝ) (u : ℝ) ≤
      ∑ k₀ : Fin n, stripProb n n (u : ℝ) (u : ℝ) (hasLRFrom r hr k₀) := by
    unfold stripCrossProb stripProb
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro ω _
    have hw := stripWeight_nonneg u.2.1 u.2.2 u.2.1 u.2.2 ω
    by_cases hLR : hasLR ω
    · simp only [hLR, ↓reduceIte]
      obtain ⟨s, t, hs, ht, hst⟩ := hLR
      have hs0 : s = (⟨0, by omega⟩, s.2) := by ext; exact hs; rfl
      have hfrom : hasLRFrom r hr s.2 ω := ⟨t, ht, hs0 ▸ hst⟩
      calc stripWeight (u : ℝ) (u : ℝ) ω
          = if hasLRFrom r hr s.2 ω then stripWeight (u : ℝ) (u : ℝ) ω else 0 := by simp [hfrom]
        _ ≤ ∑ k₀ : Fin n, if hasLRFrom r hr k₀ ω then stripWeight (u : ℝ) (u : ℝ) ω else 0 :=
            Finset.single_le_sum (f := fun k₀ ↦ if hasLRFrom r hr k₀ ω then stripWeight (u : ℝ) (u : ℝ) ω else 0) (fun k₀ _ ↦ by split_ifs <;> [exact hw; exact le_rfl]) (Finset.mem_univ s.2)
    · simp only [hLR, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hw; exact le_rfl]
  -- Bound each `stripProb n n u u (hasLRFrom r hr k₀)` by `clusterTail r u`:
  have hterm (k₀ : Fin n) :
      stripProb n n (u : ℝ) (u : ℝ) (hasLRFrom r hr k₀) ≤ clusterTail r u := by
    let D : Finset Site := Finset.univ.image (boxEmb r k₀)
    have hprob_eq : stripProb n n (u : ℝ) (u : ℝ) (hasLRFrom r hr k₀) =
        maskMean D (u : ℝ) (fun a ↦ if hasLRFrom r hr k₀ (fun v ↦ decide (boxEmb r k₀ v ∈ a)) then 1 else 0) := by
      unfold stripProb maskMean
      refine Finset.sum_bij (fun ω _ ↦ (Finset.univ.filter (fun v ↦ ω v = true)).image (boxEmb r k₀))
        ?_ ?_ ?_ ?_
      · intro ω _
        exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.filter_subset _ _))
      · intro ω₁ _ ω₂ _ heq
        funext v
        have hmem : boxEmb r k₀ v ∈ (Finset.univ.filter (fun w ↦ ω₁ w = true)).image (boxEmb r k₀) ↔
            boxEmb r k₀ v ∈ (Finset.univ.filter (fun w ↦ ω₂ w = true)).image (boxEmb r k₀) := by
          rw [heq]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have h1 : ω₁ v = true ↔ ω₂ v = true := by
          constructor
          · intro h; obtain ⟨w, hw, he⟩ := hmem.mp ⟨v, h, rfl⟩
            rwa [← boxEmb_injective r k₀ he]
          · intro h; obtain ⟨w, hw, he⟩ := hmem.mpr ⟨v, h, rfl⟩
            rwa [← boxEmb_injective r k₀ he]
        cases hω₁ : ω₁ v <;> cases hω₂ : ω₂ v <;> simp_all
      · intro a ha
        have had : a ⊆ D := Finset.mem_powerset.mp ha
        refine ⟨fun v ↦ decide (boxEmb r k₀ v ∈ a), Finset.mem_univ _, ?_⟩
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hz
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (had hz)
          exact ⟨v, hz, rfl⟩
      · intro ω _
        let a := (Finset.univ.filter (fun v ↦ ω v = true)).image (boxEmb r k₀)
        have hω_eq : (fun v ↦ decide (boxEmb r k₀ v ∈ a)) = ω := by
          funext v
          simp only [a, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hωv : ω v
          · simp only [decide_eq_false_iff_not, not_exists, not_and]
            intro w hw heq
            rw [boxEmb_injective r k₀ heq] at hw; rw [hωv] at hw; cases hw
          · simp only [decide_eq_true_eq]
            exact ⟨v, hωv, rfl⟩
        have hw : stripWeight (u : ℝ) (u : ℝ) ω =
            (u : ℝ) ^ a.card * (1 - (u : ℝ)) ^ (D \ a).card := by
          unfold stripWeight
          have h1 : ∀ v : DVert n n, siteWeight (u : ℝ) (u : ℝ) ω v =
              if ω v = true then (u : ℝ) else 1 - (u : ℝ) := by
            intro v; unfold siteWeight; cases isA v <;> simp
          simp_rw [h1]
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have hc1 : a.card = (Finset.univ.filter (fun v ↦ ω v = true)).card :=
            Finset.card_image_of_injective _ (boxEmb_injective r k₀)
          have hdiff : D \ a = (Finset.univ.filter (fun v ↦ ¬ ω v = true)).image (boxEmb r k₀) := by
            ext z
            simp only [Finset.mem_sdiff, D, a, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨v, rfl⟩, hnot⟩
              exact ⟨v, fun hv ↦ hnot ⟨v, hv, rfl⟩, rfl⟩
            · rintro ⟨v, hv, rfl⟩
              exact ⟨⟨v, rfl⟩, fun ⟨w, hw, heq⟩ ↦ hv (by rwa [← boxEmb_injective r k₀ heq])⟩
          have hc2 : (D \ a).card = (Finset.univ.filter (fun v ↦ ¬ ω v = true)).card := by
            rw [hdiff, Finset.card_image_of_injective _ (boxEmb_injective r k₀)]
          rw [hc1, hc2]
        dsimp only
        change (if hasLRFrom r hr k₀ ω then stripWeight (u : ℝ) (u : ℝ) ω else 0) = (u : ℝ) ^ a.card * (1 - (u : ℝ)) ^ (D \ a).card * (if hasLRFrom r hr k₀ (fun v ↦ decide (boxEmb r k₀ v ∈ a)) then 1 else 0)
        rw [hω_eq, hw]
        by_cases hLR : hasLRFrom r hr k₀ ω <;> simp [hLR]
    rw [hprob_eq, maskMean_event]
    calc marks.real {ω | hasLRFrom r hr k₀ (fun v ↦ decide (boxEmb r k₀ v ∈ D.filter (fun z ↦ occupiedAt u ω z = true)))}
        ≤ marks.real (bigClusterAt u r (0, 1)) := by
          apply measureReal_mono _ (measure_ne_top _ _)
          intro ω hω
          apply hasLRFrom_implies_bigCluster r hr k₀ ω u
          have heq : (fun v ↦ decide (boxEmb r k₀ v ∈ D.filter (fun z ↦ occupiedAt u ω z = true))) =
              fun v ↦ occupiedAt u ω (boxEmb r k₀ v) := by
            funext v
            have hvD : boxEmb r k₀ v ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ v)
            simp [Finset.mem_filter, hvD]
          rwa [← heq]
      _ ≤ clusterTail r u := bigClusterAt_le u r (0, 1)
  calc stripCrossProb n n (u : ℝ) (u : ℝ)
      ≤ ∑ k₀ : Fin n, stripProb n n (u : ℝ) (u : ℝ) (hasLRFrom r hr k₀) := hunion
    _ ≤ ∑ _k₀ : Fin n, clusterTail r u := Finset.sum_le_sum fun k₀ _ ↦ hterm k₀
    _ = (2 * r + 1 : ℝ) * clusterTail r u := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast [n]; ring

/-! ### Part 3: Passing to the limit `r → ∞` and the trigonometric cubic bound -/

/-- **Purely analytical cubic upper bound**: for every `u ∈ (0, 1)` with `u³ - 3u² + 1 < 0`,
`criticalProbability ≤ u`. -/
theorem critical_upper_cubic {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hcubic : u ^ 3 - 3 * u ^ 2 + 1 < 0) :
    (criticalProbability : ℝ) ≤ u := by
  by_contra hlt
  push Not at hlt
  let uI : unitInterval := ⟨u, hu0.le, hu1.le⟩
  have hu_lt : uI < criticalProbability := by exact_mod_cast hlt
  -- Define `p = 1 - √(1 - u²(2 - u))` and `q = 1 - p = √(1 - u²(2 - u))`:
  set K : ℝ := u ^ 2 * (2 - u)
  have hrad_pos : 0 < 1 - K := by
    have : 1 - K = (1 - u) * (1 + u - u ^ 2) := by dsimp [K]; ring
    have h1 : 0 < 1 - u := by linarith
    have h2 : 0 < 1 + u - u ^ 2 := by nlinarith
    nlinarith
  have hK_pos : 0 < K := mul_pos (sq_pos_of_pos hu0) (by linarith)
  set q : ℝ := Real.sqrt (1 - K)
  have hq0 : 0 < q := Real.sqrt_pos.mpr hrad_pos
  have hq_lt_u : q < u := by
    rw [Real.sqrt_lt' hu0]
    dsimp [K]; linarith
  have hq1 : q < 1 := hq_lt_u.trans hu1
  let qI : unitInterval := ⟨q, hq0.le, hq1.le⟩
  have hq_lt_pc : qI < criticalProbability := lt_trans (by exact_mod_cast hq_lt_u) hu_lt
  -- Notice `σ qI` has coercion `1 - q = 1 - √(1 - u²(2 - u))`:
  have hσq : ((unitInterval.symm qI : unitInterval) : ℝ) = 1 - Real.sqrt (1 - u ^ 2 * (2 - u)) := rfl
  -- For every `r ≥ 1`, we have `1 - crossProb qI (2r) ≤ stripCrossProb (2r+1) (2r+1) u u ≤ (2r+1) * clusterTail r u`:
  have hineq (r : ℕ) (hr : 1 ≤ r) :
      1 - crossProb qI (2 * r) ≤ (2 * r + 1 : ℝ) * clusterTail r uI := by
    have h1 : 1 - crossProb qI (2 * r) = starCrossProb (unitInterval.symm qI) (2 * r) := by
      linarith [crossProb_add_starCrossProb qI (2 * r)]
    have h2 : starCrossProb (unitInterval.symm qI) (2 * r) ≤
        stripCrossProb (2 * r + 1) (2 * r + 1) 1 (1 - Real.sqrt (1 - u ^ 2 * (2 - u))) := by
      rw [← hσq]
      simpa using starCrossProb_le_stripCrossProb (n := 2 * r + 1) (by omega) (unitInterval.symm qI)
    have h3 : stripCrossProb (2 * r + 1) (2 * r + 1) 1 (1 - Real.sqrt (1 - u ^ 2 * (2 - u))) ≤
        stripCrossProb (2 * r + 1) (2 * r + 1) u u :=
      stripCrossProb_parabolic_le (by omega) (by omega) hu0 hu1
    have h4 : stripCrossProb (2 * r + 1) (2 * r + 1) u u ≤ (2 * r + 1 : ℝ) * clusterTail r uI :=
      stripCrossProb_le_clusterTail r hr uI
    linarith
  -- LHS tends to `1`:
  have hLHS_tendsto : Tendsto (fun r : ℕ ↦ 1 - crossProb qI (2 * r)) atTop (𝓝 1) := by
    have hcross : Tendsto (crossProb qI) atTop (𝓝 0) :=
      crossProb_tendsto_zero subcritical_scaled_tail qI hq_lt_pc
    have h2r : Tendsto (fun r : ℕ ↦ 2 * r) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    simpa using tendsto_const_nhds.sub (hcross.comp h2r)
  -- RHS tends to `0`:
  have hRHS_tendsto : Tendsto (fun r : ℕ ↦ (2 * r + 1 : ℝ) * clusterTail r uI) atTop (𝓝 0) := by
    have htail : Tendsto (fun r : ℕ ↦ (r : ℝ) * clusterTail r uI) atTop (𝓝 0) :=
      subcritical_scaled_tail uI hu_lt
    have h3 : Tendsto (fun r : ℕ ↦ 3 * ((r : ℝ) * clusterTail r uI)) atTop (𝓝 0) := by
      simpa using htail.const_mul 3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun r ↦ mul_nonneg (by positivity) (by rw [clusterTail_eq_measure]; exact measureReal_nonneg)) ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have ht : 0 ≤ clusterTail r uI := by rw [clusterTail_eq_measure]; exact measureReal_nonneg
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  -- Taking limits gives `1 ≤ 0`, contradiction!
  have h10 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hLHS_tendsto hRHS_tendsto
      (eventually_ge_atTop 1 |>.mono fun r hr ↦ hineq r hr)
  linarith

/-- **Exact trigonometric upper bound**: `p_c(S) ≤ 1 - 2 sin(π/18) ≈ 0.6527036447`. -/
theorem critical_upper_trig :
    (criticalProbability : ℝ) ≤ 1 - 2 * Real.sin (Real.pi / 18) := by
  set θ : ℝ := Real.pi / 18
  set u0 : ℝ := 1 - 2 * Real.sin θ
  have hsin3 : Real.sin (3 * θ) = 1 / 2 := by
    have h3 : 3 * θ = Real.pi / 6 := by dsimp [θ]; ring
    rw [h3, Real.sin_pi_div_six]
  have hcubic0 : u0 ^ 3 - 3 * u0 ^ 2 + 1 = 0 := by
    have htriple : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 :=
      Real.sin_three_mul θ
    dsimp [u0]
    nlinarith [hsin3, htriple]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 6 := by dsimp [θ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin θ < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hθ_lt
  have hu0_pos : 0 < u0 := by dsimp [u0]; linarith
  have hu0_lt1 : u0 < 1 := by dsimp [u0]; linarith
  -- For every `u ∈ (u0, 1)`, `u³ - 3u² + 1 < 0`, so `criticalProbability ≤ u`.
  by_contra hgt
  push Not at hgt
  let u : ℝ := (u0 + min (criticalProbability : ℝ) 1) / 2
  have hu_gt : u0 < u := by
    dsimp [u]
    have hmin : u0 < min (criticalProbability : ℝ) 1 := lt_min hgt hu0_lt1
    linarith
  have hu_lt_pc : u < (criticalProbability : ℝ) := by
    dsimp [u]
    have hmin : min (criticalProbability : ℝ) 1 ≤ (criticalProbability : ℝ) := min_le_left _ _
    linarith
  have hu_lt1 : u < 1 := by
    dsimp [u]
    have hmin : min (criticalProbability : ℝ) 1 ≤ 1 := min_le_right _ _
    linarith
  have hcub_neg : u ^ 3 - 3 * u ^ 2 + 1 < 0 := by
    have hdiff : (u ^ 3 - 3 * u ^ 2 + 1) - (u0 ^ 3 - 3 * u0 ^ 2 + 1) =
        (u - u0) * (u ^ 2 + u * u0 + u0 ^ 2 - 3 * u - 3 * u0) := by ring
    have hfac : u ^ 2 + u * u0 + u0 ^ 2 - 3 * u - 3 * u0 < 0 := by
      have h1 : u * (u - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have h2 : u0 * (u0 - 1) < 0 := mul_neg_of_pos_of_neg hu0_pos (by linarith)
      have h3 : u * u0 < u := by nlinarith
      nlinarith
    have hprod : (u - u0) * (u ^ 2 + u * u0 + u0 ^ 2 - 3 * u - 3 * u0) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hfac
    linarith
  have hle := critical_upper_cubic (by linarith) hu_lt1 hcub_neg
  linarith

/-- **8-digit rational analytical upper bound**: `p_c(S) ≤ 65270365 / 100000000 = 0.65270365`. -/
theorem threshold_upper_checkerboard :
    (criticalProbability : ℝ) ≤ 65270365 / 100000000 :=
  critical_upper_cubic (by norm_num) (by norm_num) (by norm_num)

end SquareSite.Upper.Checkerboard
