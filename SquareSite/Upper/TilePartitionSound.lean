import SquareSite.Upper.TilePartition

/-!
# Soundness of Bitmask Reachability, Partition Codes, and `D₂` Orbit Monotonicity

Proves:
1. `testBit_reachMask_iff_tileReach`: bitmask fixed-point reachability `reachMask` matches
   `TorusRusso.tileReach` exactly on any `Lx × Ly` tile.
2. `partCode`, `checkPartLe`, `partLe_of_checkPartLe`: 4-bit-per-boundary-site partition codes
   (valid for any tile with `B = 2*(Lx + Ly) - 4 < 16`, including `3×4`, `4×4`, `4×5`) soundly
   certify `PartLe τ₁ τ₂`.
3. `permutePartCode`, `canonCode`, `orbit_mono_of_checkOrbitLe`: `D₂`-canonical partition codes
   and edge-monotonicity certification for `D₂`-invariant `PartLe`-monotone functions `g`.
-/

namespace SquareSite.Upper.TilePartitionSound

open scoped BigOperators
open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition

/-! ### Part 1: Fast Bit-Shift `stepMask` & Exact `tileReach` Soundness -/

section ReachSound

/-- Bitmask of sites `(x, y)` with `x + 1 < Lx`. -/
def notRightColMask (Lx Ly : ℕ) : ℕ :=
  (allSites Lx Ly).foldl (fun acc v ↦ if decide (v.1.val + 1 < Lx) then acc ||| (1 <<< siteIdx v) else acc) 0

/-- Bitmask of sites `(x, y)` with `0 < x`. -/
def notLeftColMask (Lx Ly : ℕ) : ℕ :=
  (allSites Lx Ly).foldl (fun acc v ↦ if decide (0 < v.1.val) then acc ||| (1 <<< siteIdx v) else acc) 0

/-- Bitmask of all `Lx * Ly` sites. -/
def allSitesMask (Lx Ly : ℕ) : ℕ :=
  (1 <<< (Lx * Ly)) - 1

/-- Open diagonal squares represented as `(i00, i10, i01, i11)` site indices. -/
def openDiagList (Lx Ly qm : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (allSqs Lx Ly).filterMap fun q ↦
    if qm.testBit (sqIdx q) then
      let i00 := q.2.val * Lx + q.1.val
      let i10 := i00 + 1
      let i01 := i00 + Lx
      let i11 := i01 + 1
      some (i00, i10, i01, i11)
    else none

/-- Fast one-step bitmask neighbor expansion using 4 bit-shifts + open diagonal list. -/
def fastStepMask (Lx notR notL allM sm : ℕ) (diags : List (ℕ × ℕ × ℕ × ℕ)) (mask : ℕ) : ℕ :=
  let east  := ((mask &&& notR) <<< 1) &&& sm
  let west  := ((mask &&& notL) >>> 1) &&& sm
  let north := ((mask <<< Lx) &&& allM) &&& sm
  let south := (mask >>> Lx) &&& sm
  let orth  := mask ||| east ||| west ||| north ||| south
  diags.foldl (fun acc (i00, i10, i01, i11) ↦
    let acc1 :=
      if sm.testBit i00 && sm.testBit i11 && (mask.testBit i00 || mask.testBit i11) then
        acc ||| (1 <<< i00) ||| (1 <<< i11)
      else acc
    if sm.testBit i10 && sm.testBit i01 && (mask.testBit i10 || mask.testBit i01) then
      acc1 ||| (1 <<< i10) ||| (1 <<< i01)
    else acc1) orth

/-- Fixed-point reachability using `fastStepMask`. -/
def fastReachMask (Lx notR notL allM sm : ℕ) (diags : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, mask => mask
  | fuel + 1, mask =>
    let next := fastStepMask Lx notR notL allM sm diags mask
    if next == mask then mask else fastReachMask Lx notR notL allM sm diags fuel next

theorem mem_allSites {Lx Ly : ℕ} (v : TileSite Lx Ly) : v ∈ allSites Lx Ly := by
  unfold allSites
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨v.2, v.1, rfl⟩

private theorem testBit_foldl_or {α : Type*} (l : List α) (f : α → Bool) (g : α → ℕ)
    (init k : ℕ) :
    (l.foldl (fun acc a ↦ if f a then acc ||| (1 <<< g a) else acc) init).testBit k =
      (init.testBit k || l.any (fun a ↦ f a && decide (g a = k))) := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hfa : f a = true
    · simp only [hfa, ↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow]
      cases init.testBit k <;> cases h : (g a == k) <;> simp_all
    · have hfaF : f a = false := Bool.eq_false_iff.mpr hfa
      simp [hfaF]

theorem testBit_notRightColMask {Lx Ly : ℕ} (v : TileSite Lx Ly) :
    (notRightColMask Lx Ly).testBit (siteIdx v) = decide (v.1.val + 1 < Lx) := by
  unfold notRightColMask
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases h : decide (v.1.val + 1 < Lx)
  · simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨u, _, hu1, hu2⟩
    have := siteIdx_inj hu2
    subst this
    simp_all
  · rw [List.any_eq_true]
    exact ⟨v, mem_allSites v, by simp [h]⟩

theorem testBit_notLeftColMask {Lx Ly : ℕ} (v : TileSite Lx Ly) :
    (notLeftColMask Lx Ly).testBit (siteIdx v) = decide (0 < v.1.val) := by
  unfold notLeftColMask
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases h : decide (0 < v.1.val)
  · simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨u, _, hu1, hu2⟩
    have := siteIdx_inj hu2
    subst this
    simp_all
  · rw [List.any_eq_true]
    exact ⟨v, mem_allSites v, by simp [h]⟩

theorem testBit_allSitesMask {Lx Ly : ℕ} (k : ℕ) :
    (allSitesMask Lx Ly).testBit k = decide (k < Lx * Ly) := by
  unfold allSitesMask
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

/-- Helper: bit `k` of `fastStepMask` for a valid site `v : TileSite Lx Ly` when `mask` only has
bits `< Lx * Ly` that are open in `sm`. -/
theorem testBit_fastStepMask_iff {Lx Ly sm qm mask : ℕ}
    (hmask_bound : ∀ k, mask.testBit k = true → k < Lx * Ly ∧ sm.testBit k = true)
    (v : TileSite Lx Ly) :
    (fastStepMask Lx (notRightColMask Lx Ly) (notLeftColMask Lx Ly) (allSitesMask Lx Ly) sm
      (openDiagList Lx Ly qm) mask).testBit (siteIdx v) = true ↔
    mask.testBit (siteIdx v) = true ∨
      ∃ u : TileSite Lx Ly, mask.testBit (siteIdx u) = true ∧ tileAdj (cfgOfMasks Lx Ly sm qm) u v := by
  -- First characterize the diagonal foldl
  have hdiag : ∀ (ds : List (ℕ × ℕ × ℕ × ℕ)) (init k : ℕ),
      (ds.foldl (fun acc (i00, i10, i01, i11) ↦
        let acc1 :=
          if sm.testBit i00 && sm.testBit i11 && (mask.testBit i00 || mask.testBit i11) then
            acc ||| (1 <<< i00) ||| (1 <<< i11)
          else acc
        if sm.testBit i10 && sm.testBit i01 && (mask.testBit i10 || mask.testBit i01) then
          acc1 ||| (1 <<< i10) ||| (1 <<< i01)
        else acc1) init).testBit k = true ↔
      init.testBit k = true ∨
        ∃ d ∈ ds,
          (sm.testBit d.1 = true ∧ sm.testBit d.2.2.2 = true ∧
            (mask.testBit d.1 = true ∨ mask.testBit d.2.2.2 = true) ∧ (k = d.1 ∨ k = d.2.2.2)) ∨
          (sm.testBit d.2.1 = true ∧ sm.testBit d.2.2.1 = true ∧
            (mask.testBit d.2.1 = true ∨ mask.testBit d.2.2.1 = true) ∧ (k = d.2.1 ∨ k = d.2.2.1)) := by
    intro ds
    induction ds with
    | nil => intro init k; simp
    | cons d ds ih =>
      intro init k
      rcases d with ⟨i00, i10, i01, i11⟩
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have hbit : ∀ (a b c : ℕ) (cond : Bool),
          ((if cond then a ||| (1 <<< b) ||| (1 <<< c) else a).testBit k = true) ↔
          (a.testBit k = true ∨ (cond = true ∧ (k = b ∨ k = c))) := by
        intro a b c cond
        cases cond
        · simp
        · simp only [↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
            Bool.or_eq_true, decide_eq_true_eq, true_and, or_assoc]
          exact ⟨fun h ↦ h.imp_right fun h' ↦ h'.imp Eq.symm Eq.symm,
                 fun h ↦ h.imp_right fun h' ↦ h'.imp Eq.symm Eq.symm⟩
      rw [hbit, hbit]
      simp only [Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · rintro (((h | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨d', hd', hd''⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, Or.inl rfl, Or.inl ⟨h1.1, h1.2, h2, h3⟩⟩
        · exact Or.inr ⟨_, Or.inl rfl, Or.inr ⟨h1.1, h1.2, h2, h3⟩⟩
        · exact Or.inr ⟨d', Or.inr hd', hd''⟩
      · rintro (h | ⟨d', rfl | hd', hd''⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases hd'' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩))
          · exact Or.inl (Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
        · exact Or.inr ⟨d', hd', hd''⟩
  unfold fastStepMask
  rw [hdiag]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_allSitesMask]
  have hLx : 0 < Lx := Nat.lt_of_le_of_lt (Nat.zero_le _) v.1.isLt
  have hLy : 0 < Ly := Nat.lt_of_le_of_lt (Nat.zero_le _) v.2.isLt
  have hv_lt : siteIdx v < Lx * Ly := siteIdx_lt v
  constructor
  · rintro (((((hm | ⟨⟨hge1, hmr, hnr⟩, hsv⟩) | ⟨⟨hml, hnl⟩, hsv⟩) | ⟨⟨⟨hgeL, hmn⟩, _⟩, hsv⟩) | ⟨hms, hsv⟩) |
            ⟨d, hd, hcase⟩)
    · exact Or.inl hm
    · -- East neighbor: `siteIdx v = siteIdx u + 1` with `u.1 + 1 < Lx`
      right
      have hsub_lt : siteIdx v - 1 < Lx * Ly := by omega
      let u : TileSite Lx Ly :=
        (⟨(siteIdx v - 1) % Lx, Nat.mod_lt _ hLx⟩, ⟨(siteIdx v - 1) / Lx, Nat.div_lt_of_lt_mul hsub_lt⟩)
      have hu_idx : siteIdx u = siteIdx v - 1 := by
        unfold siteIdx; dsimp [u]; have h := Nat.div_add_mod (siteIdx v - 1) Lx; rw [Nat.mul_comm] at h; exact h
      rw [← hu_idx, testBit_notRightColMask] at hnr
      have hu1_lt : u.1.val + 1 < Lx := of_decide_eq_true hnr
      have huv : v.1.val = u.1.val + 1 ∧ v.2 = u.2 := by
        have h1 : u.2.val * Lx + (u.1.val + 1) = v.2.val * Lx + v.1.val := by
          unfold siteIdx at hu_idx hge1; omega
        have h2 : (⟨u.1.val + 1, hu1_lt⟩, u.2) = v := siteIdx_inj (by unfold siteIdx; exact h1)
        exact ⟨(congrArg (fun p : TileSite Lx Ly ↦ p.1.val) h2).symm, (congrArg Prod.snd h2).symm⟩
      refine ⟨u, hu_idx ▸ hmr, (hmask_bound _ (hu_idx ▸ hmr)).2, hsv,
        Or.inl ⟨by omega, huv.2⟩⟩
    · -- West neighbor: `siteIdx u = siteIdx v + 1` with `0 < u.1`
      right
      have hml' : mask.testBit (siteIdx v + 1) = true := by rwa [Nat.add_comm]
      have hadd_lt : siteIdx v + 1 < Lx * Ly := (hmask_bound _ hml').1
      let u : TileSite Lx Ly :=
        (⟨(siteIdx v + 1) % Lx, Nat.mod_lt _ hLx⟩, ⟨(siteIdx v + 1) / Lx, Nat.div_lt_of_lt_mul hadd_lt⟩)
      have hu_idx : siteIdx u = siteIdx v + 1 := by
        unfold siteIdx; dsimp [u]; have h := Nat.div_add_mod (siteIdx v + 1) Lx; rw [Nat.mul_comm] at h; exact h
      have hnl' : (notLeftColMask Lx Ly).testBit (siteIdx v + 1) = true := by rwa [Nat.add_comm]
      rw [← hu_idx, testBit_notLeftColMask] at hnl'
      have hu1_pos : 0 < u.1.val := of_decide_eq_true hnl'
      have huv : u.1.val = v.1.val + 1 ∧ v.2 = u.2 := by
        have h1 : u.2.val * Lx + (u.1.val - 1) = v.2.val * Lx + v.1.val := by
          unfold siteIdx at hu_idx; omega
        have h2 : (⟨u.1.val - 1, by omega⟩, u.2) = v := siteIdx_inj (by unfold siteIdx; exact h1)
        exact ⟨by have := congrArg (fun p : TileSite Lx Ly ↦ p.1.val) h2; dsimp at this; omega,
               (congrArg Prod.snd h2).symm⟩
      refine ⟨u, hu_idx ▸ hml', (hmask_bound _ (hu_idx ▸ hml')).2, hsv,
        Or.inr (Or.inl ⟨by omega, huv.2⟩)⟩
    · -- North neighbor: `siteIdx v = siteIdx u + Lx`
      right
      have hv2_pos : 0 < v.2.val := by
        unfold siteIdx at hgeL; have := v.1.isLt; by_contra h; push Not at h
        have : v.2.val = 0 := by omega
        rw [this, Nat.zero_mul, Nat.zero_add] at hgeL; omega
      let u : TileSite Lx Ly := (v.1, ⟨v.2.val - 1, by omega⟩)
      have hu_idx : siteIdx u = siteIdx v - Lx := by
        unfold siteIdx; dsimp [u]
        have : (v.2.val - 1) * Lx + Lx = v.2.val * Lx := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hv2_pos]
        omega
      refine ⟨u, hu_idx ▸ hmn, (hmask_bound _ (hu_idx ▸ hmn)).2, hsv,
        Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [u]; omega⟩))⟩
    · -- South neighbor: `siteIdx u = siteIdx v + Lx`
      right
      have hms' : mask.testBit (siteIdx v + Lx) = true := by rwa [Nat.add_comm]
      have hadd_lt : siteIdx v + Lx < Lx * Ly := (hmask_bound _ hms').1
      have hv2_lt : v.2.val + 1 < Ly := by
        unfold siteIdx at hadd_lt
        have : (v.2.val + 1) * Lx ≤ v.2.val * Lx + v.1.val + Lx := by rw [Nat.add_mul, Nat.one_mul]; omega
        have : (v.2.val + 1) * Lx < Ly * Lx := by rw [Nat.mul_comm Ly Lx]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      let u : TileSite Lx Ly := (v.1, ⟨v.2.val + 1, hv2_lt⟩)
      have hu_idx : siteIdx u = siteIdx v + Lx := by
        unfold siteIdx; dsimp [u]; rw [Nat.add_mul, Nat.one_mul]; omega
      refine ⟨u, hu_idx ▸ hms', (hmask_bound _ (hu_idx ▸ hms')).2, hsv,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [u]; omega⟩)))⟩
    · -- Diagonal neighbor via `openDiagList`
      unfold openDiagList at hd
      simp only [List.mem_filterMap] at hd
      obtain ⟨q, _, hq_some⟩ := hd
      split_ifs at hq_some with hqm
      injection hq_some with hd_eq
      subst hd_eq
      dsimp only at hcase
      let c00 : TileSite Lx Ly := (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
      let c10 : TileSite Lx Ly := (⟨q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩)
      let c01 : TileSite Lx Ly := (⟨q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩)
      let c11 : TileSite Lx Ly := (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩)
      have h00 : siteIdx c00 = q.2.val * Lx + q.1.val := rfl
      have h10 : siteIdx c10 = q.2.val * Lx + q.1.val + 1 := by unfold siteIdx; dsimp [c10]; omega
      have h01 : siteIdx c01 = q.2.val * Lx + q.1.val + Lx := by unfold siteIdx; dsimp [c01]; rw [Nat.add_mul, Nat.one_mul]; omega
      have h11 : siteIdx c11 = q.2.val * Lx + q.1.val + Lx + 1 := by unfold siteIdx; dsimp [c11]; rw [Nat.add_mul, Nat.one_mul]; omega
      rcases hcase with ⟨hs0, hs1, hm01, hk01⟩ | ⟨hs0, hs1, hm01, hk01⟩
      · rcases hk01 with hk | hk
        · have hv_eq : v = c00 := siteIdx_inj (hk.trans h00.symm)
          rcases hm01 with hm0 | hm1
          · exact Or.inl (hk ▸ hm0)
          · right
            refine ⟨c11, h11.symm ▸ hm1, by simpa [cfgOfMasks, siteOfMask, h11] using hs1, by simpa [cfgOfMasks, siteOfMask, hk] using hs0,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqm, Or.inr (Or.inl ⟨by rw [hv_eq], by rw [hv_eq], rfl, rfl⟩)⟩)))⟩
        · have hv_eq : v = c11 := siteIdx_inj (hk.trans h11.symm)
          rcases hm01 with hm0 | hm1
          · right
            refine ⟨c00, h00.symm ▸ hm0, by simpa [cfgOfMasks, siteOfMask, h00] using hs0, by simpa [cfgOfMasks, siteOfMask, hk] using hs1,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqm, Or.inl ⟨rfl, rfl, by rw [hv_eq], by rw [hv_eq]⟩⟩)))⟩
          · exact Or.inl (hk ▸ hm1)
      · rcases hk01 with hk | hk
        · have hv_eq : v = c10 := siteIdx_inj (hk.trans h10.symm)
          rcases hm01 with hm0 | hm1
          · exact Or.inl (hk ▸ hm0)
          · right
            refine ⟨c01, h01.symm ▸ hm1, by simpa [cfgOfMasks, siteOfMask, h01] using hs1, by simpa [cfgOfMasks, siteOfMask, hk] using hs0,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [hv_eq], by rw [hv_eq]⟩))⟩)))⟩
        · have hv_eq : v = c01 := siteIdx_inj (hk.trans h01.symm)
          rcases hm01 with hm0 | hm1
          · right
            refine ⟨c10, h10.symm ▸ hm0, by simpa [cfgOfMasks, siteOfMask, h10] using hs0, by simpa [cfgOfMasks, siteOfMask, hk] using hs1,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqm, Or.inr (Or.inr (Or.inr ⟨by rw [hv_eq], by rw [hv_eq], rfl, rfl⟩))⟩)))⟩
          · exact Or.inl (hk ▸ hm1)
  · -- Reverse direction: `mask v` or `∃ u ∈ mask, tileAdj u v` implies bit is set
    rintro (hm | ⟨u, hum, hus, hvs, hdir⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))
    · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hqm, hd⟩
      · -- East: `v.1 = u.1 + 1, v.2 = u.2`
        left; left; left; left; right
        have hidx : siteIdx v = siteIdx u + 1 := by
          unfold siteIdx; have h2' : v.2.val = u.2.val := congrArg Fin.val h2; rw [h2']; omega
        have hge : 1 ≤ siteIdx v := by omega
        have hsub : siteIdx v - 1 = siteIdx u := by omega
        refine ⟨⟨hge, hsub ▸ hum, ?_⟩, hvs⟩
        rw [hsub, testBit_notRightColMask, decide_eq_true_eq]
        have := v.1.isLt; omega
      · -- West: `u.1 = v.1 + 1, v.2 = u.2`
        left; left; left; right
        have hidx : 1 + siteIdx v = siteIdx u := by
          unfold siteIdx; have h2' : v.2.val = u.2.val := congrArg Fin.val h2; rw [h2']; omega
        refine ⟨⟨hidx ▸ hum, ?_⟩, hvs⟩
        rw [hidx, testBit_notLeftColMask, decide_eq_true_eq]; omega
      · -- North: `v.1 = u.1, v.2 = u.2 + 1`
        left; left; right
        have hidx : siteIdx v = siteIdx u + Lx := by
          unfold siteIdx
          have h1' : v.1.val = u.1.val := congrArg Fin.val h1
          have hmul : v.2.val * Lx = (u.2.val + 1) * Lx := by congr 1; omega
          rw [h1', hmul, Nat.add_mul, Nat.one_mul]; omega
        have hge : Lx ≤ siteIdx v := by omega
        have hsub : siteIdx v - Lx = siteIdx u := by omega
        exact ⟨⟨⟨hge, hsub ▸ hum⟩, hv_lt⟩, hvs⟩
      · -- South: `v.1 = u.1, u.2 = v.2 + 1`
        left; right
        have hidx : Lx + siteIdx v = siteIdx u := by
          unfold siteIdx
          have h1' : v.1.val = u.1.val := congrArg Fin.val h1
          have hmul : u.2.val * Lx = (v.2.val + 1) * Lx := by congr 1; omega
          rw [h1', hmul, Nat.add_mul, Nat.one_mul]; omega
        exact ⟨hidx ▸ hum, hvs⟩
      · -- Diagonal via `q`
        right
        let i00 := q.2.val * Lx + q.1.val
        refine ⟨(i00, i00 + 1, i00 + Lx, i00 + Lx + 1), ?_, ?_⟩
        · unfold openDiagList
          rw [List.mem_filterMap]
          have hqm' : qm.testBit (sqIdx q) = true := hqm
          exact ⟨q, mem_allSqs q, by simp [hqm', i00]⟩
        · dsimp only
          rcases hd with ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩
          · left
            have hu_i : siteIdx u = i00 := by unfold siteIdx; rw [a1, a2]
            have hv_i : siteIdx v = i00 + Lx + 1 := by unfold siteIdx; rw [b1, b2, Nat.add_mul, Nat.one_mul]; omega
            exact ⟨hu_i ▸ hus, hv_i ▸ hvs, Or.inl (hu_i ▸ hum), Or.inr hv_i⟩
          · left
            have hv_i : siteIdx v = i00 := by unfold siteIdx; rw [a1, a2]
            have hu_i : siteIdx u = i00 + Lx + 1 := by unfold siteIdx; rw [b1, b2, Nat.add_mul, Nat.one_mul]; omega
            exact ⟨hv_i ▸ hvs, hu_i ▸ hus, Or.inr (hu_i ▸ hum), Or.inl hv_i⟩
          · right
            have hu_i : siteIdx u = i00 + Lx := by unfold siteIdx; rw [a1, a2, Nat.add_mul, Nat.one_mul]; omega
            have hv_i : siteIdx v = i00 + 1 := by unfold siteIdx; rw [b1, b2]; omega
            exact ⟨hv_i ▸ hvs, hu_i ▸ hus, Or.inr (hu_i ▸ hum), Or.inl hv_i⟩
          · right
            have hv_i : siteIdx v = i00 + Lx := by unfold siteIdx; rw [a1, a2, Nat.add_mul, Nat.one_mul]; omega
            have hu_i : siteIdx u = i00 + 1 := by unfold siteIdx; rw [b1, b2]; omega
            exact ⟨hu_i ▸ hus, hv_i ▸ hvs, Or.inl (hu_i ▸ hum), Or.inr hv_i⟩

/-- `fastStepMask` preserves the invariant `∀ k, mask.testBit k = true → k < Lx * Ly ∧ sm.testBit k = true`. -/
theorem fastStepMask_bound {Lx Ly sm qm mask : ℕ}
    (hmask : ∀ k, mask.testBit k = true → k < Lx * Ly ∧ sm.testBit k = true) :
    ∀ k, (fastStepMask Lx (notRightColMask Lx Ly) (notLeftColMask Lx Ly) (allSitesMask Lx Ly) sm
      (openDiagList Lx Ly qm) mask).testBit k = true → k < Lx * Ly ∧ sm.testBit k = true := by
  intro k hk
  -- Every bit set by `fastStepMask` is either in `mask`, or `< Lx * Ly` and in `sm`!
  have hdiag : ∀ (ds : List (ℕ × ℕ × ℕ × ℕ)) (init : ℕ),
      (∀ d ∈ ds, d.1 < Lx * Ly ∧ d.2.1 < Lx * Ly ∧ d.2.2.1 < Lx * Ly ∧ d.2.2.2 < Lx * Ly) →
      (∀ j, init.testBit j = true → j < Lx * Ly ∧ sm.testBit j = true) →
      ∀ j, (ds.foldl (fun acc (i00, i10, i01, i11) ↦
        let acc1 :=
          if sm.testBit i00 && sm.testBit i11 && (mask.testBit i00 || mask.testBit i11) then
            acc ||| (1 <<< i00) ||| (1 <<< i11)
          else acc
        if sm.testBit i10 && sm.testBit i01 && (mask.testBit i10 || mask.testBit i01) then
          acc1 ||| (1 <<< i10) ||| (1 <<< i01)
        else acc1) init).testBit j = true → j < Lx * Ly ∧ sm.testBit j = true := by
    intro ds
    induction ds with
    | nil => intro init _ hinit j hj; exact hinit j hj
    | cons d ds ih =>
      intro init hds hinit j hj
      rcases d with ⟨i00, i10, i01, i11⟩
      have hd0 := hds _ List.mem_cons_self
      have hds' : ∀ x ∈ ds, x.1 < Lx * Ly ∧ x.2.1 < Lx * Ly ∧ x.2.2.1 < Lx * Ly ∧ x.2.2.2 < Lx * Ly :=
        fun x hx ↦ hds x (List.mem_cons_of_mem _ hx)
      apply ih _ hds' _ j hj
      intro r hr
      have hstep : ∀ (a b c r : ℕ),
          (∀ t, a.testBit t = true → t < Lx * Ly ∧ sm.testBit t = true) →
          b < Lx * Ly → c < Lx * Ly →
          (if sm.testBit b && sm.testBit c && (mask.testBit b || mask.testBit c) then
            a ||| (1 <<< b) ||| (1 <<< c) else a).testBit r = true →
          r < Lx * Ly ∧ sm.testBit r = true := by
        intro a b c r ha hb hc h
        split_ifs at h with hcnd
        · simp only [Bool.and_eq_true] at hcnd
          simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
            Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h with (h | hr) | hr
          · exact ha r h
          · exact ⟨hr ▸ hb, hr ▸ hcnd.1.1⟩
          · exact ⟨hr ▸ hc, hr ▸ hcnd.1.2⟩
        · exact ha r h
      exact hstep _ i10 i01 r (fun t ht ↦ hstep init i00 i11 t hinit hd0.1 hd0.2.2.2 ht) hd0.2.1 hd0.2.2.1 hr
  apply hdiag (openDiagList Lx Ly qm) _ _ _ k hk
  · intro d hd
    unfold openDiagList at hd
    rw [List.mem_filterMap] at hd
    obtain ⟨q, _, hq_some⟩ := hd
    split_ifs at hq_some with hqm
    injection hq_some with hd_eq
    subst hd_eq
    have hq1 := q.1.isLt; have hq2 := q.2.isLt
    have h00 : q.2.val * Lx + q.1.val = siteIdx (Lx := Lx) (Ly := Ly) (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩) := rfl
    have h10 : q.2.val * Lx + q.1.val + 1 = siteIdx (Lx := Lx) (Ly := Ly) (⟨q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩) := by
      unfold siteIdx; dsimp; omega
    have h01 : q.2.val * Lx + q.1.val + Lx = siteIdx (Lx := Lx) (Ly := Ly) (⟨q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩) := by
      unfold siteIdx; dsimp; rw [Nat.add_mul, Nat.one_mul]; omega
    have h11 : q.2.val * Lx + q.1.val + Lx + 1 = siteIdx (Lx := Lx) (Ly := Ly) (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩) := by
      unfold siteIdx; dsimp; rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨h00 ▸ siteIdx_lt _, h10 ▸ siteIdx_lt _, h01 ▸ siteIdx_lt _, h11 ▸ siteIdx_lt _⟩
  · intro j hj
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_allSitesMask] at hj
    rcases hj with (((hm | ⟨⟨hge1, hmr, hnr⟩, hs⟩) | ⟨⟨hml, _⟩, hs⟩) | ⟨⟨_, hjlt⟩, hs⟩) | ⟨hms, hs⟩
    · exact hmask j hm
    · -- East: `j - 1` is in `notRightColMask`, so `j < Lx * Ly`
      have hsub_lt : j - 1 < Lx * Ly := (hmask _ hmr).1
      have hLx : 0 < Lx := by
        by_contra h0; push Not at h0
        have : Lx = 0 := by omega
        subst this; simp at hsub_lt
      let u : TileSite Lx Ly :=
        (⟨(j - 1) % Lx, Nat.mod_lt _ hLx⟩, ⟨(j - 1) / Lx, Nat.div_lt_of_lt_mul hsub_lt⟩)
      have hu_idx : siteIdx u = j - 1 := by
        unfold siteIdx; dsimp [u]; rw [Nat.mul_comm ((j - 1) / Lx) Lx, Nat.div_add_mod]
      rw [← hu_idx, testBit_notRightColMask, decide_eq_true_eq] at hnr
      have hj_idx : j = siteIdx (⟨u.1.val + 1, hnr⟩, u.2) := by unfold siteIdx at hu_idx ⊢; dsimp; omega
      exact ⟨hj_idx ▸ siteIdx_lt _, hs⟩
    · exact ⟨by have := (hmask _ hml).1; omega, hs⟩
    · exact ⟨hjlt, hs⟩
    · exact ⟨by have := (hmask _ hms).1; omega, hs⟩

/-- **Exact Reachability Soundness**: for any open site `u`, `fastReachMask` with fuel `Lx * Ly`
computes the exact set of sites `v` satisfying `tileReach (cfgOfMasks Lx Ly sm qm) u v`. -/
theorem testBit_fastReachMask_iff_tileReach {Lx Ly sm qm : ℕ}
    {u : TileSite Lx Ly} (hu : sm.testBit (siteIdx u) = true) (v : TileSite Lx Ly) :
    (fastReachMask Lx (notRightColMask Lx Ly) (notLeftColMask Lx Ly) (allSitesMask Lx Ly) sm
      (openDiagList Lx Ly qm) (Lx * Ly) (1 <<< siteIdx u)).testBit (siteIdx v) = true ↔
    tileReach (cfgOfMasks Lx Ly sm qm) u v := by
  let step := fastStepMask Lx (notRightColMask Lx Ly) (notLeftColMask Lx Ly) (allSitesMask Lx Ly) sm
    (openDiagList Lx Ly qm)
  -- Helper 1: `fastReachMask` stops at a fixed point or after `fuel` steps; in either case
  -- it equals `step^[fuel] mask` when `mask` is bounded!
  have hiter_eq : ∀ (fuel mask : ℕ),
      fastReachMask Lx (notRightColMask Lx Ly) (notLeftColMask Lx Ly) (allSitesMask Lx Ly) sm
        (openDiagList Lx Ly qm) fuel mask = step^[fuel] mask := by
    intro fuel
    induction fuel with
    | zero => intro mask; rfl
    | succ fuel ih =>
      intro mask
      unfold fastReachMask
      dsimp only
      by_cases hfp : step mask = mask
      · have hbeq : (step mask == mask) = true := beq_iff_eq.mpr hfp
        change (if (step mask == mask) = true then mask else fastReachMask Lx _ _ _ sm _ fuel (step mask)) = _
        simp only [hbeq, ↓reduceIte]
        have hconst : ∀ n, step^[n] mask = mask := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply, hfp, ihn]
        exact (hconst (fuel + 1)).symm
      · have hbeq : (step mask == mask) = false := beq_false_of_ne hfp
        change (if (step mask == mask) = true then mask else fastReachMask Lx _ _ _ sm _ fuel (step mask)) = _
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih (step mask), Function.iterate_succ_apply]
  rw [hiter_eq]
  have hinit_bound : ∀ k, (1 <<< siteIdx u).testBit k = true → k < Lx * Ly ∧ sm.testBit k = true := by
    intro k hk
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hk
    exact ⟨hk ▸ siteIdx_lt u, hk ▸ hu⟩
  have hiter_bound : ∀ n k, (step^[n] (1 <<< siteIdx u)).testBit k = true →
      k < Lx * Ly ∧ sm.testBit k = true := by
    intro n
    induction n with
    | zero => exact hinit_bound
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fastStepMask_bound ih
  -- Helper 2: `v` is in `step^[n] {u}` iff there is a `tileAdj` path of length `≤ n` from `u` to `v`.
  have hlen_iff : ∀ (n : ℕ) (w : TileSite Lx Ly),
      (step^[n] (1 <<< siteIdx u)).testBit (siteIdx w) = true ↔
      ∃ l : List (TileSite Lx Ly), l.length ≤ n + 1 ∧ l.head? = some u ∧ l.getLast? = some w ∧
        ∀ i (hi : i + 1 < l.length), tileAdj (cfgOfMasks Lx Ly sm qm) l[i] l[i + 1] := by
    intro n
    induction n with
    | zero =>
      intro w
      simp only [Function.iterate_zero, id_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · intro h
        have hw : u = w := siteIdx_inj h
        subst hw
        exact ⟨[u], le_rfl, rfl, rfl, fun i hi ↦ by simp at hi⟩
      · rintro ⟨l, hlen, hhead, hlast, _⟩
        cases l with
        | nil => simp at hhead
        | cons a l' =>
          cases l' with
          | nil =>
            simp at hhead hlast
            subst hhead; subst hlast; rfl
          | cons _ _ => simp at hlen
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', testBit_fastStepMask_iff (hiter_bound n), ih]
      constructor
      · rintro (⟨l, hlen, hhead, hlast, hstep⟩ | ⟨x, hx, hxw⟩)
        · exact ⟨l, by omega, hhead, hlast, hstep⟩
        · obtain ⟨l, hlen, hhead, hlast, hstep⟩ := (ih x).1 hx
          have hne : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
          refine ⟨l ++ [w], by simp; omega, by rw [List.head?_append_of_ne_nil _ hne]; exact hhead,
            by simp, ?_⟩
          intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < l.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hstep i hlt
          · have hi_eq : i = l.length - 1 := by omega
            subst hi_eq
            have hli : (l ++ [w])[l.length - 1] = x := by
              rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hne]
              have := List.getLast?_eq_some_getLast hne
              rw [hlast] at this; exact Option.some.inj this.symm
            have hlw : (l ++ [w])[l.length - 1 + 1] = w := by
              have : l.length - 1 + 1 = l.length := by
                have := List.length_pos_iff.mpr hne; omega
              simp [this]
            rw [hli, hlw]; exact hxw
      · rintro ⟨l, hlen, hhead, hlast, hstep⟩
        by_cases hle : l.length ≤ n + 1
        · exact Or.inl ⟨l, hle, hhead, hlast, hstep⟩
        · right
          have hge2 : 2 ≤ l.length := by omega
          let x := l[l.length - 2]'(by omega)
          have hlast_w : l[l.length - 1]'(by omega) = w := by
            have hne : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
            rw [← List.getLast_eq_getElem hne]
            have := List.getLast?_eq_some_getLast hne
            rw [hlast] at this; exact Option.some.inj this.symm
          have hxw : tileAdj (cfgOfMasks Lx Ly sm qm) x w := by
            have := hstep (l.length - 2) (by omega)
            have hidx : l.length - 2 + 1 = l.length - 1 := by omega
            simp only [hidx, hlast_w] at this
            exact this
          let l' := l.take (l.length - 1)
          have hl'_len : l'.length = l.length - 1 := by simp [l']
          have hl'_ne : l' ≠ [] := by intro h; rw [h] at hl'_len; simp at hl'_len; omega
          have hl'_head : l'.head? = some u := by
            have h0 : l'[0]'(by omega) = u := by
              simp only [l', List.getElem_take]
              have hne : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
              rw [← List.head_eq_getElem_zero hne]
              have := List.head?_eq_some_head hne
              rw [hhead] at this; exact Option.some.inj this.symm
            rw [List.head?_eq_some_head hl'_ne, List.head_eq_getElem_zero hl'_ne, h0]
          have hl'_last : l'.getLast? = some x := by
            rw [List.getLast?_eq_some_getLast hl'_ne, List.getLast_eq_getElem hl'_ne]
            simp only [l', x, hl'_len, List.getElem_take]
            simp only [show l.length - 1 - 1 = l.length - 2 by omega]
          refine ⟨x, (ih x).2 ⟨l', by omega, hl'_head, hl'_last, fun i hi ↦ ?_⟩, hxw⟩
          simp only [l', List.getElem_take]
          exact hstep i (by omega)
  -- Now prove `tileReach u v ↔ ∃ path of length ≤ Lx * Ly + 1` (by shortening cycles!).
  rw [hlen_iff]
  constructor
  · rintro ⟨l, _, hhead, hlast, hstep⟩
    refine ⟨hu, ?_⟩
    -- Induct on `l` to build `ReflTransGen (tileAdj ...) u v`
    have hne : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
    have h0 : l[0]'(List.length_pos_iff.mpr hne) = u := by
      rw [← List.head_eq_getElem_zero hne]
      have := List.head?_eq_some_head hne
      rw [hhead] at this; exact Option.some.inj this.symm
    have hL : l[l.length - 1]'(by have := List.length_pos_iff.mpr hne; omega) = v := by
      rw [← List.getLast_eq_getElem hne]
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this; exact Option.some.inj this.symm
    suffices ∀ j (hj : j < l.length), Relation.ReflTransGen (tileAdj (cfgOfMasks Lx Ly sm qm)) u l[j] by
      simpa [hL] using this (l.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
    intro j
    induction j with
    | zero => intro hj; rw [h0]
    | succ m ihm => intro hj; exact (ihm (by omega)).tail (hstep m hj)
  · rintro ⟨_, hrt⟩
    -- Extract a list path from `hrt`, then pick a minimal-length list path; a minimal path is Nodup,
    -- hence has length `≤ Fintype.card (TileSite Lx Ly) = Lx * Ly ≤ Lx * Ly + 1`!
    have hex : ∃ l : List (TileSite Lx Ly), l.head? = some u ∧ l.getLast? = some v ∧
        ∀ i (hi : i + 1 < l.length), tileAdj (cfgOfMasks Lx Ly sm qm) l[i] l[i + 1] := by
      induction hrt with
      | refl => exact ⟨[u], rfl, rfl, fun i hi ↦ by simp at hi⟩
      | @tail b c _ hbc ih =>
        obtain ⟨l, hhead, hlast, hstep⟩ := ih
        have hne : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
        refine ⟨l ++ [c], by rw [List.head?_append_of_ne_nil _ hne]; exact hhead, by simp, ?_⟩
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hstep i hlt
        · have hi_eq : i = l.length - 1 := by omega
          subst hi_eq
          have hli : (l ++ [c])[l.length - 1] = b := by
            rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hne]
            have := List.getLast?_eq_some_getLast hne
            rw [hlast] at this; exact Option.some.inj this.symm
          have hlc : (l ++ [c])[l.length - 1 + 1] = c := by
            have hpos := List.length_pos_iff.mpr hne
            simp [show l.length - 1 + 1 = l.length by omega]
          rw [hli, hlc]; exact hbc
    -- Strong induction on `k` to find a `Nodup` path of length `≤ k`
    suffices ∀ k (l : List (TileSite Lx Ly)), l.length ≤ k →
        l.head? = some u → l.getLast? = some v →
        (∀ i (hi : i + 1 < l.length), tileAdj (cfgOfMasks Lx Ly sm qm) l[i] l[i + 1]) →
        ∃ l' : List (TileSite Lx Ly), l'.Nodup ∧ l'.head? = some u ∧ l'.getLast? = some v ∧
          ∀ i (hi : i + 1 < l'.length), tileAdj (cfgOfMasks Lx Ly sm qm) l'[i] l'[i + 1] by
      obtain ⟨l, hh, hl, hs⟩ := hex
      obtain ⟨l', hnd, hh', hl', hs'⟩ := this l.length l le_rfl hh hl hs
      have hcard : l'.length ≤ Lx * Ly := by
        have h1 : l'.length ≤ Fintype.card (TileSite Lx Ly) := hnd.length_le_card
        simpa [TileSite] using h1
      exact ⟨l', by omega, hh', hl', hs'⟩
    intro k
    induction k with
    | zero => intro l hlen hh; cases l <;> simp at hlen hh
    | succ k ih =>
      intro l hlen hh hl hs
      by_cases hnd : l.Nodup
      · exact ⟨l, hnd, hh, hl, hs⟩
      · -- Find duplicate indices `i < j` with `l[i] = l[j]` and splice out `l[i+1..j]`!
        simp only [List.nodup_iff_injective_getElem, Function.Injective, not_forall] at hnd
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hne_fin⟩ := hnd
        dsimp only at hij
        have hne : i ≠ j := fun h ↦ hne_fin (Fin.ext h)
        clear hne_fin
        wlog hlt : i < j generalizing i j
        · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
        let l' := l.take (i + 1) ++ l.drop (j + 1)
        have hlen' : l'.length ≤ k := by
          simp only [l', List.length_append, List.length_take, List.length_drop]; omega
        have htake_ne : l.take (i + 1) ≠ [] := by
          intro h; have hlen0 := congrArg List.length h
          simp only [List.length_take, List.length_nil] at hlen0; omega
        have hh' : l'.head? = some u := by
          rw [show l' = l.take (i + 1) ++ l.drop (j + 1) from rfl,
            List.head?_append_of_ne_nil _ htake_ne]
          have hne_l : l ≠ [] := by intro h; rw [h] at hh; simp at hh
          rw [List.head?_eq_some_head htake_ne, List.head_eq_getElem_zero htake_ne, List.getElem_take]
          rw [← List.head_eq_getElem_zero hne_l]
          have := List.head?_eq_some_head hne_l
          rw [hh] at this; exact congrArg some (Option.some.inj this.symm)
        have hl' : l'.getLast? = some v := by
          have hne' : l' ≠ [] := by simp [l', htake_ne]
          rw [List.getLast?_eq_some_getLast hne', List.getLast_eq_getElem hne']
          have hne_l : l ≠ [] := by intro h; rw [h] at hl; simp at hl
          have hlast_eq : l'[l'.length - 1]'(by have := List.length_pos_iff.mpr hne'; omega) =
              l[l.length - 1]'(by have := List.length_pos_iff.mpr hne_l; omega) := by
            by_cases hdrop : j + 1 < l.length
            · have htlen : (l.take (i + 1)).length = i + 1 := by simp; omega
              have hlen_eq : l'.length = (i + 1) + (l.length - (j + 1)) := by
                simp only [l', List.length_append, List.length_take, List.length_drop]; omega
              rw [show l'[l'.length - 1] = (l.take (i + 1) ++ l.drop (j + 1))[l'.length - 1] from rfl,
                List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
            · have hj_last : j = l.length - 1 := by omega
              have hdrop_nil : l.drop (j + 1) = [] := by simp; omega
              have hl'_eq : l' = l.take (i + 1) := by simp [l', hdrop_nil]
              have hli : l'[l'.length - 1]'(by have := List.length_pos_iff.mpr hne'; omega) = l[i] := by
                simp only [hl'_eq, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length),
                  Nat.add_sub_cancel, List.getElem_take]
              rw [hli, hij]; congr 1
          rw [hlast_eq, ← List.getLast_eq_getElem hne_l]
          have := List.getLast?_eq_some_getLast hne_l
          rw [hl] at this; exact congrArg some (Option.some.inj this.symm)
        have hs' : ∀ m (hm : m + 1 < l'.length), tileAdj (cfgOfMasks Lx Ly sm qm) l'[m] l'[m + 1] := by
          intro m hm
          have htlen : (l.take (i + 1)).length = i + 1 := by simp; omega
          by_cases hm1 : m + 1 < i + 1
          · simp only [l', List.getElem_append_left (by omega : m < (l.take (i + 1)).length),
              List.getElem_append_left (by omega : m + 1 < (l.take (i + 1)).length), List.getElem_take]
            exact hs m (by omega)
          · by_cases hm2 : m = i
            · subst m
              simp only [l', List.getElem_append_left (by omega : i < (l.take (i + 1)).length),
                List.getElem_take, List.getElem_append_right (by omega : (l.take (i + 1)).length ≤ i + 1),
                List.getElem_drop]
              rw [hij]
              have hidx_eq : j + 1 + (i + 1 - (l.take (i + 1)).length) = j + 1 := by omega
              convert hs j (by simp only [l', List.length_append, List.length_take, List.length_drop] at hm; omega) using 2
            · simp only [l', List.getElem_append_right (by omega : (l.take (i + 1)).length ≤ m),
                List.getElem_append_right (by omega : (l.take (i + 1)).length ≤ m + 1),
                List.getElem_drop]
              have h1 : j + 1 + (m + 1 - (l.take (i + 1)).length) = (j + 1 + (m - (l.take (i + 1)).length)) + 1 := by omega
              convert hs (j + 1 + (m - (l.take (i + 1)).length))
                (by simp only [l', List.length_append, List.length_take, List.length_drop] at hm; omega) using 2
        exact ih l' hlen' hh' hl' hs'

end ReachSound

/-! ### Part 2: 4-Bit Boundary Partition Codes & `PartLe` Soundness -/

section PartitionCode

/-- Canonical list of boundary sites of `Lx × Ly` (length `B = 2*(Lx + Ly) - 4`). -/
def isTileBdyBool {Lx Ly : ℕ} (v : TileSite Lx Ly) : Bool :=
  (v.1.val == 0) || (v.1.val + 1 == Lx) || (v.2.val == 0) || (v.2.val + 1 == Ly)

theorem isTileBdyBool_eq_true {Lx Ly : ℕ} (v : TileSite Lx Ly) :
    isTileBdyBool v = true ↔ isTileBdy v := by
  unfold isTileBdyBool isTileBdy
  simp only [Bool.or_eq_true, beq_iff_eq]
  have := v.1.isLt; have := v.2.isLt; omega

def bdyList (Lx Ly : ℕ) : List (TileSite Lx Ly) :=
  (allSites Lx Ly).filter isTileBdyBool

theorem mem_bdyList_iff {Lx Ly : ℕ} {v : TileSite Lx Ly} :
    v ∈ bdyList Lx Ly ↔ isTileBdy v := by
  simp [bdyList, mem_allSites, isTileBdyBool_eq_true]

/-- Extract the `b`-th 4-bit nibble of partition code `P`. -/
def nibble (P b : ℕ) : ℕ := (P >>> (4 * b)) % 16

theorem nibble_sum_nibbles (B : ℕ) (f : ℕ → ℕ) (hf : ∀ b < B, f b < 16) (b : ℕ) (hb : b < B) :
    nibble ((List.range B).foldl (fun acc i ↦ acc + (f i <<< (4 * i))) 0) b = f b := by
  -- Use `lane 4 b` from `TileCertEngine`!
  have hlane : ∀ x, nibble x b = lane 4 b x := by
    intro x; unfold nibble lane; simp [Nat.shiftLeft_eq]
  rw [hlane]
  -- Each term `f i <<< (4 * i)` is `< 2^(4 * B)` and has all other 4-bit lanes zero!
  have hfold : ∀ (n : ℕ), n ≤ B →
      ((List.range n).foldl (fun acc i ↦ acc + (f i <<< (4 * i))) 0) < 2 ^ (4 * B) ∧
      ∀ m < B, lane 4 m ((List.range n).foldl (fun acc i ↦ acc + (f i <<< (4 * i))) 0) =
        if m < n then f m else 0 := by
    intro n
    induction n with
    | zero =>
      intro _; refine ⟨Nat.two_pow_pos _, fun m _ ↦ by simp [lane]⟩
    | succ n ih =>
      intro hle
      obtain ⟨hprev_lt, hprev_lane⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range n).foldl (fun acc i ↦ acc + (f i <<< (4 * i))) 0
      set term := f n <<< (4 * n)
      have hfn : f n < 16 := hf n (by omega)
      have hterm_lt : term < 2 ^ (4 * B) := by
        dsimp [term]
        rw [Nat.shiftLeft_eq]
        have h1 : f n * 2 ^ (4 * n) < 2 ^ 4 * 2 ^ (4 * n) :=
          Nat.mul_lt_mul_of_pos_right hfn (Nat.two_pow_pos _)
        have h2 : 2 ^ 4 * 2 ^ (4 * n) = 2 ^ (4 * (n + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have h3 : 2 ^ (4 * (n + 1)) ≤ 2 ^ (4 * B) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hterm_lane : ∀ m < B, lane 4 m term = if m = n then f n else 0 := by
        intro m hm
        unfold lane; dsimp [term]
        simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        by_cases hmn : m = n
        · subst hmn
          rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt hfn]
          simp
        · simp only [hmn, ↓reduceIte]
          by_cases hlt : m < n
          · have hpow : 2 ^ (4 * n) = 2 ^ (4 * m) * 2 ^ (4 * (n - m)) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, show f n * (2 ^ (4 * m) * 2 ^ (4 * (n - m))) = (f n * 2 ^ (4 * (n - m))) * 2 ^ (4 * m) by ring,
              Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
            have hpow2 : 2 ^ (4 * (n - m)) = 2 ^ 4 * 2 ^ (4 * (n - m - 1)) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow2, show f n * (2 ^ 4 * 2 ^ (4 * (n - m - 1))) = 2 ^ 4 * (f n * 2 ^ (4 * (n - m - 1))) by ring]
            exact Nat.mul_mod_right _ _
          · have hgt : n < m := by omega
            have hlt_pow : f n * 2 ^ (4 * n) < 2 ^ (4 * m) := by
              have h1 : f n * 2 ^ (4 * n) < 2 ^ 4 * 2 ^ (4 * n) :=
                Nat.mul_lt_mul_of_pos_right hfn (Nat.two_pow_pos _)
              have h2 : 2 ^ 4 * 2 ^ (4 * n) ≤ 2 ^ (4 * m) := by
                rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            rw [Nat.div_eq_of_lt hlt_pow, Nat.zero_mod]
      have hno : ∀ m < B, lane 4 m acc + lane 4 m term < 2 ^ 4 := by
        intro m hm
        rw [hprev_lane m hm, hterm_lane m hm]
        have hfm := hf m hm; split_ifs <;> omega
      obtain ⟨hadd_lt, hadd_lane⟩ := lane_add_no_carry hprev_lt hterm_lt hno
      refine ⟨hadd_lt, fun m hm ↦ ?_⟩
      rw [hadd_lane m hm, hprev_lane m hm, hterm_lane m hm]
      by_cases hmn : m < n
      · have hne : m ≠ n := by omega
        have hlt2 : m < n + 1 := by omega
        simp [hmn, hne, hlt2]
      · by_cases heq : m = n
        · subst heq; simp
        · have hnot : ¬ (m < n + 1) := by omega
          simp [hmn, heq, hnot]
  simpa [hb] using (hfold B le_rfl).2 b hb

/-- Compute the 4-bit-per-boundary-site canonical partition code of `(sm, qm)`.
For each boundary site `b ∈ 0..B-1`:
- `0` if closed,
- `c + 1` where `c` is the smallest boundary site index reachable from `b` in `(sm, qm)`. -/
def partCode (Lx Ly sm qm : ℕ) : ℕ :=
  let bdy := bdyList Lx Ly
  let B := bdy.length
  let notR := notRightColMask Lx Ly
  let notL := notLeftColMask Lx Ly
  let allM := allSitesMask Lx Ly
  let diags := openDiagList Lx Ly qm
  (List.range B).foldl (fun acc b ↦
    match bdy[b]? with
    | none => acc
    | some vb =>
      if sm.testBit (siteIdx vb) then
        let cm := fastReachMask Lx notR notL allM sm diags (Lx * Ly) (1 <<< siteIdx vb)
        let rep := (List.range B).find? (fun c ↦
          match bdy[c]? with
          | some vc => cm.testBit (siteIdx vc)
          | none => false) |>.getD b
        acc + ((rep + 1) <<< (4 * b))
      else acc) 0

/-- Check whether partition code `P1` is finer than `P2` (`PartLe`), in `O(B)` bit ops! -/
def checkPartLe (B P1 P2 : ℕ) : Bool :=
  (List.range B).all fun b ↦
    let l1 := nibble P1 b
    if l1 == 0 then true
    else
      let l2 := nibble P2 b
      (l2 != 0) && (l2 == nibble P2 (l1 - 1))

/-- Characterize `nibble (partCode Lx Ly sm qm) b`:
- equals `0` iff `bdy[b]` is closed,
- equals `c + 1` where `c` is the minimum boundary index reachable from `bdy[b]`. -/
theorem nibble_partCode {Lx Ly sm qm : ℕ} (hB : (bdyList Lx Ly).length < 16)
    (b : ℕ) (hb : b < (bdyList Lx Ly).length) :
    let bdy := bdyList Lx Ly
    let τ := cfgOfMasks Lx Ly sm qm
    (nibble (partCode Lx Ly sm qm) b = 0 ↔ τ.1 (bdy[b]'hb) = false) ∧
    (∀ c, nibble (partCode Lx Ly sm qm) b = c + 1 →
      ∃ hc : c < bdy.length, tileReach τ (bdy[b]'hb) (bdy[c]'hc) ∧
        ∀ c' (hc' : c' < bdy.length), tileReach τ (bdy[b]'hb) (bdy[c']'hc') → c ≤ c') := by
  let bdy := bdyList Lx Ly
  let B := bdy.length
  let τ := cfgOfMasks Lx Ly sm qm
  let notR := notRightColMask Lx Ly
  let notL := notLeftColMask Lx Ly
  let allM := allSitesMask Lx Ly
  let diags := openDiagList Lx Ly qm
  let f : ℕ → ℕ := fun i ↦
    match bdy[i]? with
    | none => 0
    | some vb =>
      if sm.testBit (siteIdx vb) then
        let cm := fastReachMask Lx notR notL allM sm diags (Lx * Ly) (1 <<< siteIdx vb)
        let rep := (List.range B).find? (fun c ↦
          match bdy[c]? with
          | some vc => cm.testBit (siteIdx vc)
          | none => false) |>.getD i
        rep + 1
      else 0
  have hpart_eq : partCode Lx Ly sm qm = (List.range B).foldl (fun acc i ↦ acc + (f i <<< (4 * i))) 0 := by
    unfold partCode
    dsimp only
    congr 1
    funext acc i
    dsimp only [f, bdy, B, notR, notL, allM, diags]
    cases bdy[i]? with
    | none => simp
    | some vb =>
      dsimp only
      by_cases hopen : sm.testBit (siteIdx vb) = true <;> simp [hopen]
  have hB' : B < 16 := hB
  have hf_lt : ∀ i < B, f i < 16 := by
    intro i hi
    dsimp only [f]
    rw [List.getElem?_eq_getElem hi]
    dsimp only
    split_ifs with hopen
    · generalize hfind : (List.range B).find? (fun c ↦
        match bdy[c]? with
        | some vc => (fastReachMask Lx notR notL allM sm diags (Lx * Ly) (1 <<< siteIdx (bdy[i]'hi))).testBit (siteIdx vc)
        | none => false) = res
      cases res with
      | none => simp only [Option.getD_none]; omega
      | some c =>
        have hc_mem := List.mem_of_find?_eq_some hfind
        rw [List.mem_range] at hc_mem
        simp only [Option.getD_some]; omega
    · omega
  have hnib : nibble (partCode Lx Ly sm qm) b = f b := by
    rw [hpart_eq]; exact nibble_sum_nibbles B f hf_lt b hb
  rw [hnib]
  dsimp only [f]
  rw [List.getElem?_eq_getElem hb]
  dsimp only
  constructor
  · split_ifs with hopen
    · constructor
      · intro h; dsimp only at h
      · intro hf; change sm.testBit (siteIdx (bdy[b]'hb)) = false at hf; rw [hopen] at hf; contradiction
    · have hf : sm.testBit (siteIdx (bdy[b]'hb)) = false := Bool.eq_false_iff.mpr hopen
      exact ⟨fun _ ↦ hf, fun _ ↦ rfl⟩
  · intro c hc_eq
    split_ifs at hc_eq with hopen
    · set cm := fastReachMask Lx notR notL allM sm diags (Lx * Ly) (1 <<< siteIdx (bdy[b]'hb))
      have hb_reach : cm.testBit (siteIdx (bdy[b]'hb)) = true :=
        (testBit_fastReachMask_iff_tileReach hopen (bdy[b]'hb)).2 ⟨hopen, .refl⟩
      have hex_find : ∃ c0, (List.range B).find? (fun c ↦
          match bdy[c]? with | some vc => cm.testBit (siteIdx vc) | none => false) = some c0 := by
        cases hfind : (List.range B).find? (fun c ↦
            match bdy[c]? with | some vc => cm.testBit (siteIdx vc) | none => false) with
        | some c0 => exact ⟨c0, rfl⟩
        | none =>
          exfalso
          have := List.find?_eq_none.mp hfind b (List.mem_range.mpr hb)
          rw [List.getElem?_eq_getElem hb] at this
          exact this hb_reach
      obtain ⟨c0, hfind⟩ := hex_find
      rw [hfind, Option.getD_some] at hc_eq
      have hc0_eq : c0 = c := by omega
      rcases hc0_eq with rfl
      have hc_lt : c0 < B := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hc_pred := List.find?_some hfind
      rw [List.getElem?_eq_getElem hc_lt] at hc_pred
      refine ⟨hc_lt, (testBit_fastReachMask_iff_tileReach hopen (bdy[c0]'hc_lt)).1 hc_pred, ?_⟩
      intro c' hc' hreach'
      have hbit' : cm.testBit (siteIdx (bdy[c']'hc')) = true :=
        (testBit_fastReachMask_iff_tileReach hopen (bdy[c']'hc')).2 hreach'
      by_contra hgt
      have hlt : c' < c0 := by omega
      have hnot : (match bdy[c']? with | some vc => cm.testBit (siteIdx vc) | none => false) = false := by
        have hidx := List.find?_eq_some_iff_getElem.mp hfind
        obtain ⟨_, i, hi, hget_i, hfirst⟩ := hidx
        have hi_eq : i = c0 := by simpa [List.getElem_range] using hget_i
        have := hfirst c' (by omega)
        simpa [List.getElem_range] using this
      rw [List.getElem?_eq_getElem hc'] at hnot
      dsimp only at hnot
      rw [hbit'] at hnot; contradiction

/-- **Exact `PartLe` Soundness**: `checkPartLe` on 4-bit partition codes certifies `PartLe`! -/
private theorem tileAdj_symm {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
    (h : tileAdj τ u v) : tileAdj τ v u := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hq, hd⟩
  · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
  · right; right; right; right
    refine ⟨q, hq, ?_⟩
    rcases hd with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))

theorem tileReach_symm {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
    (h : tileReach τ u v) : tileReach τ v u := by
  rcases h with ⟨hu, hrt⟩
  induction hrt with
  | refl => exact ⟨hu, .refl⟩
  | @tail b c _ hbc ih =>
    exact ⟨hbc.2.1, (Relation.ReflTransGen.single (tileAdj_symm hbc)).trans ih.2⟩

theorem tileReach_trans {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v w : TileSite Lx Ly}
    (h1 : tileReach τ u v) (h2 : tileReach τ v w) : tileReach τ u w :=
  ⟨h1.1, h1.2.trans h2.2⟩

theorem partLe_of_checkPartLe {Lx Ly sm₁ qm₁ sm₂ qm₂ : ℕ}
    (hB : (bdyList Lx Ly).length < 16)
    (hok : checkPartLe (bdyList Lx Ly).length (partCode Lx Ly sm₁ qm₁) (partCode Lx Ly sm₂ qm₂) = true) :
    PartLe (cfgOfMasks Lx Ly sm₁ qm₁) (cfgOfMasks Lx Ly sm₂ qm₂) := by
  let bdy := bdyList Lx Ly
  let B := bdy.length
  let τ₁ := cfgOfMasks Lx Ly sm₁ qm₁
  let τ₂ := cfgOfMasks Lx Ly sm₂ qm₂
  have hall : ∀ b < B,
      let l1 := nibble (partCode Lx Ly sm₁ qm₁) b
      l1 = 0 ∨ (nibble (partCode Lx Ly sm₂ qm₂) b ≠ 0 ∧
        nibble (partCode Lx Ly sm₂ qm₂) b = nibble (partCode Lx Ly sm₂ qm₂) (l1 - 1)) := by
    intro b hb
    unfold checkPartLe at hok
    rw [List.all_eq_true] at hok
    have h := hok b (List.mem_range.mpr hb)
    dsimp only at h
    split_ifs at h with h0
    · exact Or.inl (beq_iff_eq.mp h0)
    · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      exact Or.inr h
  -- Helper: two open boundary sites have the same `nibble (partCode τ) b` iff `tileReach τ`.
  have hsame_rep : ∀ (sm qm : ℕ) (i j : ℕ) (hi : i < B) (hj : j < B),
      tileReach (cfgOfMasks Lx Ly sm qm) (bdy[i]'hi) (bdy[j]'hj) →
      nibble (partCode Lx Ly sm qm) i = nibble (partCode Lx Ly sm qm) j := by
    intro sm qm i j hi hj hreach
    have hi_ne : nibble (partCode Lx Ly sm qm) i ≠ 0 := by
      intro h0
      have h1 := (nibble_partCode hB i hi).1.1 h0
      have h2 := hreach.1; change (cfgOfMasks Lx Ly sm qm).1 (bdyList Lx Ly)[i] = true at h2; rw [h1] at h2; contradiction
    have hj_ne : nibble (partCode Lx Ly sm qm) j ≠ 0 := by
      intro h0
      have h1 := (nibble_partCode hB j hj).1.1 h0
      have hopen_j : (cfgOfMasks Lx Ly sm qm).1 (bdyList Lx Ly)[j] = true := (tileReach_symm hreach).1
      rw [h1] at hopen_j; contradiction
    obtain ⟨ci, hci⟩ : ∃ ci, nibble (partCode Lx Ly sm qm) i = ci + 1 :=
      ⟨nibble (partCode Lx Ly sm qm) i - 1, by omega⟩
    obtain ⟨cj, hcj⟩ : ∃ cj, nibble (partCode Lx Ly sm qm) j = cj + 1 :=
      ⟨nibble (partCode Lx Ly sm qm) j - 1, by omega⟩
    obtain ⟨hci_lt, hri, hmini⟩ := (nibble_partCode hB i hi).2 ci hci
    obtain ⟨hcj_lt, hrj, hminj⟩ := (nibble_partCode hB j hj).2 cj hcj
    have hle1 : ci ≤ cj := hmini cj hcj_lt (tileReach_trans hreach hrj)
    have hle2 : cj ≤ ci := hminj ci hci_lt (tileReach_trans (tileReach_symm hreach) hri)
    omega
  intro v₁ v₂ hv₁ hv₂ hreach₁
  have hm₁ : v₁ ∈ bdy := mem_bdyList_iff.mpr hv₁
  have hm₂ : v₂ ∈ bdy := mem_bdyList_iff.mpr hv₂
  let i₁ := bdy.idxOf v₁
  let i₂ := bdy.idxOf v₂
  have hi₁ : i₁ < B := List.idxOf_lt_length_of_mem hm₁
  have hi₂ : i₂ < B := List.idxOf_lt_length_of_mem hm₂
  have hv₁_eq : bdy[i₁]'hi₁ = v₁ := List.getElem_idxOf _
  have hv₂_eq : bdy[i₂]'hi₂ = v₂ := List.getElem_idxOf _
  have hr12 : tileReach τ₁ (bdy[i₁]'hi₁) (bdy[i₂]'hi₂) := by rwa [hv₁_eq, hv₂_eq]
  have hrep1 : nibble (partCode Lx Ly sm₁ qm₁) i₁ = nibble (partCode Lx Ly sm₁ qm₁) i₂ :=
    hsame_rep sm₁ qm₁ i₁ i₂ hi₁ hi₂ hr12
  have hl1_ne : nibble (partCode Lx Ly sm₁ qm₁) i₁ ≠ 0 := by
    intro h0
    have h1 := (nibble_partCode hB i₁ hi₁).1.1 h0
    have h2 : (cfgOfMasks Lx Ly sm₁ qm₁).1 (bdyList Lx Ly)[i₁] = true := hr12.1
    rw [h1] at h2; contradiction
  have hok₁ := (hall i₁ hi₁).resolve_left hl1_ne
  have hok₂ := (hall i₂ hi₂).resolve_left (hrep1 ▸ hl1_ne)
  have hrep2 : nibble (partCode Lx Ly sm₂ qm₂) i₁ = nibble (partCode Lx Ly sm₂ qm₂) i₂ := by
    rw [hok₁.2, hok₂.2, hrep1]
  obtain ⟨c, hc⟩ : ∃ c, nibble (partCode Lx Ly sm₂ qm₂) i₁ = c + 1 :=
    ⟨nibble (partCode Lx Ly sm₂ qm₂) i₁ - 1, by omega⟩
  obtain ⟨hc_lt, hr_1c, _⟩ := (nibble_partCode hB i₁ hi₁).2 c hc
  obtain ⟨_, hr_2c, _⟩ := (nibble_partCode hB i₂ hi₂).2 c (hrep2.symm.trans hc)
  have hr2 : tileReach τ₂ (bdy[i₁]'hi₁) (bdy[i₂]'hi₂) := tileReach_trans hr_1c (tileReach_symm hr_2c)
  rwa [hv₁_eq, hv₂_eq] at hr2

end PartitionCode

end SquareSite.Upper.TilePartitionSound
