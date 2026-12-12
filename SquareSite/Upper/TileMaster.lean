import SquareSite.Upper.TilePartitionSound

open scoped BigOperators

namespace SquareSite.Upper.TileMaster
open SquareSite.Upper.TorusRusso SquareSite.Upper.TileVerifier SquareSite.Upper.TilePartition SquareSite.Upper.TilePartitionSound SquareSite.Upper.TileCertEngine

/-! # Master Certificate Theorem for Rectangular Site Percolation Tiles

Connects:
1. `D₂` symmetry (`Fin 4` flips) on `TileCfg Lx Ly` and 4-bit boundary partition codes,
2. `checkFlipPartLe` soundness for orbit equality (`orbitVal_eq_g`) and orbit poset edges (`orbitVal_le`),
3. `D₂`-reduced active-square marginalization (`sum_tileDWeight_D2_reduced`),
4. Generic verified flow domination via `TileCertEngine.flow_balance_of_checkPackedFlow`.
-/

/-! ### Part 1: `D₂` Group Action on Sites, Squares, and Configurations -/

section D2Action

/-- `D₂` group multiplication (XOR on `Fin 4`). -/
def d2Mul (f₁ f₂ : Fin 4) : Fin 4 :=
  ⟨(f₁.val ^^^ f₂.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem d2Mul_self (f : Fin 4) : d2Mul f f = 0 := by
  fin_cases f <;> decide

theorem d2Mul_comm (f₁ f₂ : Fin 4) : d2Mul f₁ f₂ = d2Mul f₂ f₁ := by
  fin_cases f₁ <;> fin_cases f₂ <;> decide

/-- `D₂` flip on tile sites: `0 = id`, `1 = flipX`, `2 = flipY`, `3 = flipX ∘ flipY`. -/
def d2SiteFlip {Lx Ly : ℕ} (f : Fin 4) (v : TileSite Lx Ly) : TileSite Lx Ly :=
  match f.val with
  | 0 => v
  | 1 => siteFlipX v
  | 2 => siteFlipY v
  | _ => siteFlipX (siteFlipY v)

/-- `D₂` flip on tile squares. -/
def d2SqFlip {Lx Ly : ℕ} (f : Fin 4) (q : TileSq Lx Ly) : TileSq Lx Ly :=
  match f.val with
  | 0 => q
  | 1 => sqFlipX q
  | 2 => sqFlipY q
  | _ => sqFlipX (sqFlipY q)

/-- `D₂` flip on tile configurations. -/
def d2TileFlip {Lx Ly : ℕ} (f : Fin 4) (τ : TileCfg Lx Ly) : TileCfg Lx Ly :=
  match f.val with
  | 0 => τ
  | 1 => tileFlipX τ
  | 2 => tileFlipY τ
  | _ => tileFlipX (tileFlipY τ)

theorem siteFlipX_siteFlipY_comm {Lx Ly : ℕ} (v : TileSite Lx Ly) :
    siteFlipX (siteFlipY v) = siteFlipY (siteFlipX v) := rfl

theorem sqFlipX_sqFlipY_comm {Lx Ly : ℕ} (q : TileSq Lx Ly) :
    sqFlipX (sqFlipY q) = sqFlipY (sqFlipX q) := rfl

theorem tileFlipX_tileFlipY_comm {Lx Ly : ℕ} (τ : TileCfg Lx Ly) :
    tileFlipX (tileFlipY τ) = tileFlipY (tileFlipX τ) := by
  ext v <;> rfl

theorem d2SiteFlip_invol {Lx Ly : ℕ} (f : Fin 4) (v : TileSite Lx Ly) :
    d2SiteFlip f (d2SiteFlip f v) = v := by
  fin_cases f
  · rfl
  · exact siteFlipX_invol v
  · exact siteFlipY_invol v
  · exact Prod.ext (Fin.ext (by simp [d2SiteFlip, siteFlipX, siteFlipY]; have := v.1.isLt; omega))
      (Fin.ext (by simp [d2SiteFlip, siteFlipX, siteFlipY]; have := v.2.isLt; omega))

theorem d2SiteFlip_mul {Lx Ly : ℕ} (f₁ f₂ : Fin 4) (v : TileSite Lx Ly) :
    d2SiteFlip f₁ (d2SiteFlip f₂ v) = d2SiteFlip (d2Mul f₁ f₂) v := by
  fin_cases f₁ <;> fin_cases f₂ <;>
    exact Prod.ext
      (Fin.ext (by simp [d2SiteFlip, d2Mul, siteFlipX, siteFlipY]; try (have := v.1.isLt; omega)))
      (Fin.ext (by simp [d2SiteFlip, d2Mul, siteFlipX, siteFlipY]; try (have := v.2.isLt; omega)))

theorem d2TileFlip_fst {Lx Ly : ℕ} (f : Fin 4) (τ : TileCfg Lx Ly) (v : TileSite Lx Ly) :
    (d2TileFlip f τ).1 v = τ.1 (d2SiteFlip f v) := by
  fin_cases f <;> rfl

theorem d2TileFlip_snd {Lx Ly : ℕ} (f : Fin 4) (τ : TileCfg Lx Ly) (q : TileSq Lx Ly) :
    (d2TileFlip f τ).2 q = τ.2 (d2SqFlip f q) := by
  fin_cases f <;> rfl

theorem d2SqFlip_mul {Lx Ly : ℕ} (f₁ f₂ : Fin 4) (q : TileSq Lx Ly) :
    d2SqFlip f₁ (d2SqFlip f₂ q) = d2SqFlip (d2Mul f₁ f₂) q := by
  fin_cases f₁ <;> fin_cases f₂ <;>
    exact Prod.ext
      (Fin.ext (by simp [d2SqFlip, d2Mul, sqFlipX, sqFlipY]; try (have := q.1.isLt; omega)))
      (Fin.ext (by simp [d2SqFlip, d2Mul, sqFlipX, sqFlipY]; try (have := q.2.isLt; omega)))

theorem d2TileFlip_invol {Lx Ly : ℕ} (f : Fin 4) (τ : TileCfg Lx Ly) :
    d2TileFlip f (d2TileFlip f τ) = τ := by
  apply Prod.ext
  · funext v; rw [d2TileFlip_fst, d2TileFlip_fst, d2SiteFlip_invol]
  · funext q; rw [d2TileFlip_snd, d2TileFlip_snd, d2SqFlip_mul, d2Mul_self]; rfl

theorem d2TileFlip_mul {Lx Ly : ℕ} (f₁ f₂ : Fin 4) (τ : TileCfg Lx Ly) :
    d2TileFlip f₁ (d2TileFlip f₂ τ) = d2TileFlip (d2Mul f₁ f₂) τ := by
  apply Prod.ext
  · funext v; rw [d2TileFlip_fst, d2TileFlip_fst, d2TileFlip_fst, d2SiteFlip_mul, d2Mul_comm]
  · funext q; rw [d2TileFlip_snd, d2TileFlip_snd, d2TileFlip_snd, d2SqFlip_mul, d2Mul_comm]

theorem g_d2TileFlip {Lx Ly : ℕ} {g : TileCfg Lx Ly → ℝ}
    (hX : ∀ τ, g (tileFlipX τ) = g τ) (hY : ∀ τ, g (tileFlipY τ) = g τ)
    (f : Fin 4) (τ : TileCfg Lx Ly) : g (d2TileFlip f τ) = g τ := by
  fin_cases f
  · rfl
  · exact hX τ
  · exact hY τ
  · change g (tileFlipX (tileFlipY τ)) = g τ; rw [hX, hY]

theorem tileAdj_d2TileFlip {Lx Ly : ℕ} (f : Fin 4) (τ : TileCfg Lx Ly) (u v : TileSite Lx Ly) :
    tileAdj (d2TileFlip f τ) u v ↔ tileAdj τ (d2SiteFlip f u) (d2SiteFlip f v) := by
  constructor
  · intro h
    fin_cases f
    · exact h
    · exact tileAdj_flipX h
    · exact tileAdj_flipY h
    · exact tileAdj_flipY (tileAdj_flipX h)
  · intro h
    have hback : tileAdj (d2TileFlip f (d2TileFlip f τ)) (d2SiteFlip f u) (d2SiteFlip f v) := by
      rwa [d2TileFlip_invol]
    fin_cases f
    · exact h
    · simpa [d2SiteFlip, siteFlipX_invol] using tileAdj_flipX hback
    · simpa [d2SiteFlip, siteFlipY_invol] using tileAdj_flipY hback
    · dsimp [d2SiteFlip] at hback ⊢
      have h1 := tileAdj_flipY (tileAdj_flipX hback)
      simpa [siteFlipX_invol, siteFlipY_invol,
        show ∀ w : TileSite Lx Ly, siteFlipY (siteFlipX (siteFlipY w)) = siteFlipX (siteFlipY (siteFlipY w)) from fun _ ↦ rfl] using h1

theorem tileReach_d2TileFlip {Lx Ly : ℕ} (f : Fin 4) (τ : TileCfg Lx Ly) (u v : TileSite Lx Ly) :
    tileReach (d2TileFlip f τ) u v ↔ tileReach τ (d2SiteFlip f u) (d2SiteFlip f v) := by
  constructor
  · rintro ⟨ho, hrt⟩
    refine ⟨by rwa [← d2TileFlip_fst f τ u], hrt.lift (d2SiteFlip f) fun _ _ hab ↦ (tileAdj_d2TileFlip f τ _ _).mp hab⟩
  · rintro ⟨ho, hrt⟩
    refine ⟨by rw [d2TileFlip_fst]; exact ho, ?_⟩
    have h := hrt.lift (d2SiteFlip f) fun a b hab ↦
      (tileAdj_d2TileFlip f τ _ _).mpr (by simpa [d2SiteFlip_invol] using hab)
    simpa [Function.onFun, d2SiteFlip_invol] using h

theorem isTileBdy_d2SiteFlip {Lx Ly : ℕ} (f : Fin 4) (v : TileSite Lx Ly) :
    isTileBdy (d2SiteFlip f v) ↔ isTileBdy v := by
  constructor
  · intro h
    have h2 : isTileBdy (d2SiteFlip f (d2SiteFlip f v)) := by
      fin_cases f
      · exact h
      · exact isTileBdy_siteFlipX h
      · exact isTileBdy_siteFlipY h
      · exact isTileBdy_siteFlipX (isTileBdy_siteFlipY h)
    rwa [d2SiteFlip_invol] at h2
  · intro h
    fin_cases f
    · exact h
    · exact isTileBdy_siteFlipX h
    · exact isTileBdy_siteFlipY h
    · exact isTileBdy_siteFlipX (isTileBdy_siteFlipY h)

end D2Action

/-! ### Part 2: Boundary Flip Permutations & `checkFlipPartLe` Soundness -/

section FlipPartCode

/-- Find the boundary index of `d2SiteFlip f (bdy[b])` for each `b ∈ 0..B-1`. -/
def flipPerm (Lx Ly : ℕ) (f : Fin 4) : List ℕ :=
  let bdy := bdyList Lx Ly
  bdy.map fun v ↦
    let v' := d2SiteFlip f v
    (List.range bdy.length).find? (fun j ↦
      match bdy[j]? with
      | some w => (w.1.val == v'.1.val) && (w.2.val == v'.2.val)
      | none => false) |>.getD 0

theorem flipPerm_length (Lx Ly : ℕ) (f : Fin 4) :
    (flipPerm Lx Ly f).length = (bdyList Lx Ly).length := by
  simp [flipPerm]

theorem bdyList_flipPerm {Lx Ly : ℕ} (f : Fin 4) (b : ℕ) (hb : b < (bdyList Lx Ly).length) :
    let bdy := bdyList Lx Ly
    let j := (flipPerm Lx Ly f).getD b 0
    ∃ hj : j < bdy.length, bdy[j]'hj = d2SiteFlip f (bdy[b]'hb) := by
  intro bdy j
  have hb_flip : b < (flipPerm Lx Ly f).length := by rw [flipPerm_length]; exact hb
  have hj_eq : j = ((List.range bdy.length).find? (fun i ↦
      match bdy[i]? with
      | some w => (w.1.val == (d2SiteFlip f (bdy[b]'hb)).1.val) &&
                  (w.2.val == (d2SiteFlip f (bdy[b]'hb)).2.val)
      | none => false) |>.getD 0) := by
    dsimp only [j]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_flip, Option.getD_some]
    simp only [flipPerm, List.getElem_map]; rfl
  have hv'_mem : d2SiteFlip f (bdy[b]'hb) ∈ bdy := by
    rw [mem_bdyList_iff, isTileBdy_d2SiteFlip, ← mem_bdyList_iff]
    exact List.getElem_mem hb
  obtain ⟨k, hk, hbk⟩ := List.getElem_of_mem hv'_mem
  cases hfind : (List.range bdy.length).find? (fun i ↦
      match bdy[i]? with
      | some w => (w.1.val == (d2SiteFlip f (bdy[b]'hb)).1.val) &&
                  (w.2.val == (d2SiteFlip f (bdy[b]'hb)).2.val)
      | none => false) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind k (List.mem_range.mpr hk)
    rw [List.getElem?_eq_getElem hk] at hnone
    dsimp only at hnone
    rw [hbk] at hnone
    simp at hnone
  | some c =>
    have hjc : j = c := by rw [hj_eq, hfind]; rfl
    have hc_lt : c < bdy.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hc_pred := List.find?_some hfind
    rw [List.getElem?_eq_getElem hc_lt] at hc_pred
    dsimp only at hc_pred
    simp only [Bool.and_eq_true, beq_iff_eq] at hc_pred
    refine ⟨hjc ▸ hc_lt, ?_⟩
    subst hjc
    exact Prod.ext (Fin.ext hc_pred.1) (Fin.ext hc_pred.2)

theorem bdyList_nodup (Lx Ly : ℕ) : (bdyList Lx Ly).Nodup := by
  unfold bdyList
  refine List.Nodup.filter _ ?_
  unfold allSites
  rw [List.nodup_flatMap]
  refine ⟨fun y _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange Lx).map (fun _ _ h ↦ (Prod.mk.inj h).1)
  · exact (List.nodup_finRange Ly).imp fun {y₁ y₂} hne v hv₁ hv₂ ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and] at hv₁ hv₂
      obtain ⟨x₁, rfl⟩ := hv₁
      obtain ⟨x₂, h2⟩ := hv₂
      exact hne (Prod.mk.inj h2).2.symm

theorem flipPerm_invol {Lx Ly : ℕ} (f : Fin 4) (b : ℕ) (hb : b < (bdyList Lx Ly).length) :
    (flipPerm Lx Ly f).getD ((flipPerm Lx Ly f).getD b 0) 0 = b := by
  obtain ⟨hj, hbj⟩ := bdyList_flipPerm f b hb
  obtain ⟨hk, hbk⟩ := bdyList_flipPerm f ((flipPerm Lx Ly f).getD b 0) hj
  rw [hbj, d2SiteFlip_invol] at hbk
  exact (List.nodup_iff_injective_getElem.mp (bdyList_nodup Lx Ly)) (a₁ := ⟨_, hk⟩) (a₂ := ⟨b, hb⟩) hbk
    |> congrArg Fin.val

theorem flipPerm_mul {Lx Ly : ℕ} (f₁ f₂ : Fin 4) (b : ℕ) (hb : b < (bdyList Lx Ly).length) :
    (flipPerm Lx Ly f₁).getD ((flipPerm Lx Ly f₂).getD b 0) 0 =
    (flipPerm Lx Ly (d2Mul f₁ f₂)).getD b 0 := by
  obtain ⟨hj, hbj⟩ := bdyList_flipPerm f₂ b hb
  obtain ⟨hk, hbk⟩ := bdyList_flipPerm f₁ ((flipPerm Lx Ly f₂).getD b 0) hj
  obtain ⟨hm, hbm⟩ := bdyList_flipPerm (d2Mul f₁ f₂) b hb
  rw [hbj, d2SiteFlip_mul] at hbk
  exact (List.nodup_iff_injective_getElem.mp (bdyList_nodup Lx Ly)) (a₁ := ⟨_, hk⟩) (a₂ := ⟨_, hm⟩)
    (hbk.trans hbm.symm) |> congrArg Fin.val

/-- Check that a 4-bit partition code `C` is well-formed (every nonzero nibble points to a
valid representative in `0..B-1` with the same nibble). -/
def isValidCode (B C : ℕ) : Bool :=
  (List.range B).all fun b ↦
    let l := nibble C b
    if l == 0 then true
    else decide (l - 1 < B) && (nibble C (l - 1) == l)

/-- Check `CodeLeFlip` under boundary permutation `π` in `O(B)` bit ops! -/
def checkFlipPartLe (B : ℕ) (π : List ℕ) (C₁ C₂ : ℕ) : Bool :=
  (List.range B).all fun b ↦
    let b' := π.getD b 0
    let l1 := nibble C₁ b'
    if l1 == 0 then true
    else
      let l2 := nibble C₂ b
      (l2 != 0) && (l2 == nibble C₂ (π.getD (l1 - 1) 0))

/-- Abstract boundary-partition refinement under `D₂` flip `f`. -/
def CodeLeFlip (Lx Ly : ℕ) (f : Fin 4) (C₁ C₂ : ℕ) : Prop :=
  let B := (bdyList Lx Ly).length
  let π := flipPerm Lx Ly f
  (∀ b < B, nibble C₁ (π.getD b 0) ≠ 0 → nibble C₂ b ≠ 0) ∧
  (∀ b₁ < B, ∀ b₂ < B,
    nibble C₁ (π.getD b₁ 0) ≠ 0 →
    nibble C₁ (π.getD b₁ 0) = nibble C₁ (π.getD b₂ 0) →
    nibble C₂ b₁ ≠ 0 ∧ nibble C₂ b₁ = nibble C₂ b₂)

theorem codeLeFlip_of_checkFlipPartLe {Lx Ly : ℕ} {f : Fin 4} {C₁ C₂ : ℕ}
    (hchk : checkFlipPartLe (bdyList Lx Ly).length (flipPerm Lx Ly f) C₁ C₂ = true) :
    CodeLeFlip Lx Ly f C₁ C₂ := by
  let B := (bdyList Lx Ly).length
  let π := flipPerm Lx Ly f
  have hall : ∀ b < B,
      let b' := π.getD b 0
      let l1 := nibble C₁ b'
      l1 = 0 ∨ (nibble C₂ b ≠ 0 ∧ nibble C₂ b = nibble C₂ (π.getD (l1 - 1) 0)) := by
    intro b hb
    unfold checkFlipPartLe at hchk
    rw [List.all_eq_true] at hchk
    have h := hchk b (List.mem_range.mpr hb)
    dsimp only at h
    by_cases hl1 : nibble C₁ (π.getD b 0) = 0
    · exact Or.inl hl1
    · right
      simp only [List.getD_eq_getElem?_getD] at hl1 ⊢
      simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ite_eq_left_iff, not_imp_comm] at h
      by_contra hneg
      have := h (by simpa [π, List.getD_eq_getElem?_getD] using hl1)
      exact hneg (by simpa [π, List.getD_eq_getElem?_getD] using this)
  refine ⟨fun b hb hne ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne heq ↦ ?_⟩
  · rcases hall b hb with h0 | ⟨h2, _⟩
    · exact absurd h0 hne
    · exact h2
  · rcases hall b₁ hb₁ with h0 | ⟨h2₁, hrep₁⟩
    · exact absurd h0 hne
    · rcases hall b₂ hb₂ with h0 | ⟨_, hrep₂⟩
      · exact absurd (heq.trans h0) hne
      · refine ⟨h2₁, ?_⟩
        rw [hrep₁, hrep₂, heq]

theorem codeLeFlip_trans {Lx Ly : ℕ} {f₁ f₂ : Fin 4} {C₁ C₂ C₃ : ℕ}
    (h₁ : CodeLeFlip Lx Ly f₁ C₁ C₂) (h₂ : CodeLeFlip Lx Ly f₂ C₂ C₃) :
    CodeLeFlip Lx Ly (d2Mul f₁ f₂) C₁ C₃ := by
  let B := (bdyList Lx Ly).length
  refine ⟨fun b hb hne ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne heq ↦ ?_⟩
  · obtain ⟨hj, _⟩ := bdyList_flipPerm f₂ b hb
    rw [← flipPerm_mul f₁ f₂ b hb] at hne
    exact h₂.1 b hb (h₁.1 _ hj hne)
  · obtain ⟨hj₁, _⟩ := bdyList_flipPerm f₂ b₁ hb₁
    obtain ⟨hj₂, _⟩ := bdyList_flipPerm f₂ b₂ hb₂
    rw [← flipPerm_mul f₁ f₂ b₁ hb₁] at hne heq
    rw [← flipPerm_mul f₁ f₂ b₂ hb₂] at heq
    obtain ⟨hmid_ne, hmid_eq⟩ := h₁.2 _ hj₁ _ hj₂ hne heq
    exact h₂.2 b₁ hb₁ b₂ hb₂ hmid_ne hmid_eq

theorem partLe_of_codeLeFlip {Lx Ly : ℕ} (hB : (bdyList Lx Ly).length < 16)
    {f : Fin 4} {sm₁ qm₁ sm₂ qm₂ : ℕ}
    (h : CodeLeFlip Lx Ly f (partCode Lx Ly sm₁ qm₁) (partCode Lx Ly sm₂ qm₂)) :
    PartLe (d2TileFlip f (cfgOfMasks Lx Ly sm₁ qm₁)) (cfgOfMasks Lx Ly sm₂ qm₂) := by
  let bdy := bdyList Lx Ly
  let τ₁ := cfgOfMasks Lx Ly sm₁ qm₁
  let τ₂ := cfgOfMasks Lx Ly sm₂ qm₂
  let P₁ := partCode Lx Ly sm₁ qm₁
  let P₂ := partCode Lx Ly sm₂ qm₂
  have getBdyIdx : ∀ u : TileSite Lx Ly, isTileBdy u → ∃ b, ∃ hb : b < bdy.length, bdy[b]'hb = u := by
    intro u hu
    exact List.getElem_of_mem (mem_bdyList_iff.mpr hu)
  intro u v hu hv hreach
  obtain ⟨b₁, hb₁, rfl⟩ := getBdyIdx u hu
  obtain ⟨b₂, hb₂, rfl⟩ := getBdyIdx v hv
  obtain ⟨hb₁', hbb₁'⟩ := bdyList_flipPerm f b₁ hb₁
  obtain ⟨hb₂', hbb₂'⟩ := bdyList_flipPerm f b₂ hb₂
  rw [tileReach_d2TileFlip, ← hbb₁', ← hbb₂'] at hreach
  have h1_ne : nibble P₁ ((flipPerm Lx Ly f).getD b₁ 0) ≠ 0 := by
    intro h0
    have := (nibble_partCode hB _ hb₁').1.mp h0
    rw [hreach.1] at this; contradiction
  -- Since `bdy[b₁']` and `bdy[b₂']` are connected in `τ₁`, they share the same minimum rep!
  have h1_eq : nibble P₁ ((flipPerm Lx Ly f).getD b₁ 0) = nibble P₁ ((flipPerm Lx Ly f).getD b₂ 0) := by
    obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁, nibble P₁ ((flipPerm Lx Ly f).getD b₁ 0) = c₁ + 1 :=
      Nat.exists_eq_succ_of_ne_zero h1_ne
    have h2_open : τ₁.1 (bdy[(flipPerm Lx Ly f).getD b₂ 0]'hb₂') = true :=
      tileReach_end_open hreach
    have h2_ne : nibble P₁ ((flipPerm Lx Ly f).getD b₂ 0) ≠ 0 := by
      intro h0; have := (nibble_partCode hB _ hb₂').1.mp h0; rw [h2_open] at this; contradiction
    obtain ⟨c₂, hc₂_eq⟩ : ∃ c₂, nibble P₁ ((flipPerm Lx Ly f).getD b₂ 0) = c₂ + 1 :=
      Nat.exists_eq_succ_of_ne_zero h2_ne
    obtain ⟨hc₁_lt, hr₁, hmin₁⟩ := (nibble_partCode hB _ hb₁').2 c₁ hc₁_eq
    obtain ⟨hc₂_lt, hr₂, hmin₂⟩ := (nibble_partCode hB _ hb₂').2 c₂ hc₂_eq
    have hsymm := tileReach_symm hreach
    have hle1 : c₁ ≤ c₂ := hmin₁ c₂ hc₂_lt ⟨hreach.1, hreach.2.trans hr₂.2⟩
    have hle2 : c₂ ≤ c₁ := hmin₂ c₁ hc₁_lt ⟨h2_open, hsymm.2.trans hr₁.2⟩
    rw [hc₁_eq, hc₂_eq]; omega
  obtain ⟨h2_ne, h2_eq⟩ := h.2 b₁ hb₁ b₂ hb₂ h1_ne h1_eq
  obtain ⟨c, hc_eq⟩ : ∃ c, nibble P₂ b₁ = c + 1 := Nat.exists_eq_succ_of_ne_zero h2_ne
  obtain ⟨hc_lt, hr₁, _⟩ := (nibble_partCode hB b₁ hb₁).2 c hc_eq
  obtain ⟨_, hr₂, _⟩ := (nibble_partCode hB b₂ hb₂).2 c (h2_eq.symm.trans hc_eq)
  have hsymm₂ := tileReach_symm hr₂
  exact ⟨hr₁.1, hr₁.2.trans hsymm₂.2⟩
where
  tileReach_end_open {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
      (h : tileReach τ u v) : τ.1 v = true := by
    cases h.2 with
    | refl => exact h.1
    | tail _ hadj => exact hadj.2.1
  tileReach_symm {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
      (h : tileReach τ u v) : tileReach τ v u := by
    refine ⟨tileReach_end_open h, ?_⟩
    induction h.2 with
    | refl => exact .refl
    | tail _ hadj ih => exact Relation.ReflTransGen.head (tileAdj_symm_aux hadj) (ih ⟨h.1, ‹_›⟩)
  tileAdj_symm_aux {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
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

/-! ### Part 3: Canonical Orbit Value `orbitVal` & Monotonicity -/

/-- The canonical value of a `D₂`-invariant monotone function `g : TileCfg Lx Ly → ℝ`
at an abstract 4-bit boundary partition code `C`. -/
noncomputable def orbitVal (Lx Ly : ℕ) (g : TileCfg Lx Ly → ℝ) (C : ℕ) : ℝ :=
  sSup { x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f : Fin 4),
    CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) C ∧
    x = g (cfgOfMasks Lx Ly sm.val qm.val) }

private theorem orbitVal_set_bddAbove (Lx Ly : ℕ) (g : TileCfg Lx Ly → ℝ) (C : ℕ) :
    BddAbove { x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f : Fin 4),
      CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) C ∧
      x = g (cfgOfMasks Lx Ly sm.val qm.val) } := by
  refine (Set.Finite.bddAbove ?_)
  refine (Set.finite_range (fun p : Fin (2 ^ (Lx * Ly)) × Fin (2 ^ ((Lx - 1) * (Ly - 1))) ↦
    g (cfgOfMasks Lx Ly p.1.val p.2.val))).subset ?_
  rintro x ⟨sm, qm, _, _, rfl⟩
  exact ⟨(sm, qm), rfl⟩

theorem orbitVal_nonneg {Lx Ly : ℕ} {g : TileCfg Lx Ly → ℝ}
    (hg0 : ∀ τ, 0 ≤ g τ) (C : ℕ) : 0 ≤ orbitVal Lx Ly g C := by
  unfold orbitVal
  by_cases hne : ({ x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f : Fin 4),
      CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) C ∧
      x = g (cfgOfMasks Lx Ly sm.val qm.val) }).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rcases hx with ⟨sm, qm, f, hle, rfl⟩
    exact le_trans (hg0 _) (le_csSup (orbitVal_set_bddAbove Lx Ly g C) ⟨sm, qm, f, hle, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem orbitVal_le_of_checkFlipPartLe {Lx Ly : ℕ} {g : TileCfg Lx Ly → ℝ}
    (hg0 : ∀ τ, 0 ≤ g τ) {f : Fin 4} {C₁ C₂ : ℕ}
    (hchk : checkFlipPartLe (bdyList Lx Ly).length (flipPerm Lx Ly f) C₁ C₂ = true) :
    orbitVal Lx Ly g C₁ ≤ orbitVal Lx Ly g C₂ := by
  have hle : CodeLeFlip Lx Ly f C₁ C₂ := codeLeFlip_of_checkFlipPartLe hchk
  have hsub :
      { x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f' : Fin 4),
        CodeLeFlip Lx Ly f' (partCode Lx Ly sm.val qm.val) C₁ ∧
        x = g (cfgOfMasks Lx Ly sm.val qm.val) } ⊆
      { x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f' : Fin 4),
        CodeLeFlip Lx Ly f' (partCode Lx Ly sm.val qm.val) C₂ ∧
        x = g (cfgOfMasks Lx Ly sm.val qm.val) } := by
    rintro x ⟨sm, qm, f', h', rfl⟩
    exact ⟨sm, qm, d2Mul f' f, codeLeFlip_trans h' hle, rfl⟩
  by_cases hne : ({ x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f' : Fin 4),
      CodeLeFlip Lx Ly f' (partCode Lx Ly sm.val qm.val) C₁ ∧
      x = g (cfgOfMasks Lx Ly sm.val qm.val) }).Nonempty
  · exact csSup_le_csSup (orbitVal_set_bddAbove Lx Ly g C₂) hne hsub
  · unfold orbitVal
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact orbitVal_nonneg hg0 C₂

theorem orbitVal_eq_g {Lx Ly : ℕ} (hB : (bdyList Lx Ly).length < 16)
    {g : TileCfg Lx Ly → ℝ}
    (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    (hgX : ∀ τ, g (tileFlipX τ) = g τ) (hgY : ∀ τ, g (tileFlipY τ) = g τ)
    {sm : Fin (2 ^ (Lx * Ly))} {qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))}
    {f : Fin 4} {C : ℕ}
    (h1 : checkFlipPartLe (bdyList Lx Ly).length (flipPerm Lx Ly f) (partCode Lx Ly sm.val qm.val) C = true)
    (h2 : checkFlipPartLe (bdyList Lx Ly).length (flipPerm Lx Ly f) C (partCode Lx Ly sm.val qm.val) = true) :
    g (cfgOfMasks Lx Ly sm.val qm.val) = orbitVal Lx Ly g C := by
  have hle1 : CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) C := codeLeFlip_of_checkFlipPartLe h1
  have hle2 : CodeLeFlip Lx Ly f C (partCode Lx Ly sm.val qm.val) := codeLeFlip_of_checkFlipPartLe h2
  apply le_antisymm
  · exact le_csSup (orbitVal_set_bddAbove Lx Ly g C) ⟨sm, qm, f, hle1, rfl⟩
  · have hne : ({ x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f : Fin 4),
        CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) C ∧
        x = g (cfgOfMasks Lx Ly sm.val qm.val) }).Nonempty :=
      ⟨g (cfgOfMasks Lx Ly sm.val qm.val), sm, qm, f, hle1, rfl⟩
    apply csSup_le hne
    rintro x ⟨sm', qm', f', h', rfl⟩
    have hcomp : CodeLeFlip Lx Ly (d2Mul f' f) (partCode Lx Ly sm'.val qm'.val) (partCode Lx Ly sm.val qm.val) :=
      codeLeFlip_trans h' hle2
    have hpart : PartLe (d2TileFlip (d2Mul f' f) (cfgOfMasks Lx Ly sm'.val qm'.val))
        (cfgOfMasks Lx Ly sm.val qm.val) := partLe_of_codeLeFlip hB hcomp
    calc g (cfgOfMasks Lx Ly sm'.val qm'.val)
        = g (d2TileFlip (d2Mul f' f) (cfgOfMasks Lx Ly sm'.val qm'.val)) := (g_d2TileFlip hgX hgY _ _).symm
      _ ≤ g (cfgOfMasks Lx Ly sm.val qm.val) := hg_mono _ _ hpart

end FlipPartCode

/-! ### Part 4: `D₂`-Orbit Reduction on Active Site Masks -/

section D2SiteReduction

/-- Flip a site bitmask `sm` under `f : Fin 4`. -/
def flipSiteMask (Lx Ly : ℕ) (f : Fin 4) (sm : ℕ) : ℕ :=
  (allSites Lx Ly).foldl (fun acc v ↦
    if sm.testBit (siteIdx (d2SiteFlip f v)) then acc ||| (1 <<< siteIdx v) else acc) 0

theorem testBit_flipSiteMask {Lx Ly : ℕ} (f : Fin 4) (sm : ℕ) (v : TileSite Lx Ly) :
    (flipSiteMask Lx Ly f sm).testBit (siteIdx v) = sm.testBit (siteIdx (d2SiteFlip f v)) := by
  have hfold : ∀ (l : List (TileSite Lx Ly)) (init : ℕ),
      (l.foldl (fun acc w ↦ if sm.testBit (siteIdx (d2SiteFlip f w)) then acc ||| (1 <<< siteIdx w) else acc) init).testBit (siteIdx v) =
      (init.testBit (siteIdx v) || (decide (v ∈ l) && sm.testBit (siteIdx (d2SiteFlip f v)))) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons w ws ih =>
      intro init
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hvw : v = w
      · subst hvw
        cases hsm : sm.testBit (siteIdx (d2SiteFlip f v)) <;>
          simp [Nat.testBit_or, Nat.shiftLeft_eq]
      · have hne : siteIdx w ≠ siteIdx v := fun h ↦ hvw (siteIdx_inj h).symm
        cases hsm : sm.testBit (siteIdx (d2SiteFlip f w)) <;>
          simp [Nat.testBit_or, Nat.shiftLeft_eq, hne, hvw]
  unfold flipSiteMask
  rw [hfold]
  simp [mem_allSites]

theorem flipSiteMask_lt {Lx Ly : ℕ} (f : Fin 4) (sm : ℕ) :
    flipSiteMask Lx Ly f sm < 2 ^ (Lx * Ly) := by
  have hfold : ∀ (l : List (TileSite Lx Ly)) (init : ℕ),
      init < 2 ^ (Lx * Ly) →
      (l.foldl (fun acc w ↦ if sm.testBit (siteIdx (d2SiteFlip f w)) then acc ||| (1 <<< siteIdx w) else acc) init) < 2 ^ (Lx * Ly) := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons w ws ih =>
      intro init hi
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · apply Nat.or_lt_two_pow hi
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by norm_num) (siteIdx_lt w)
      · exact hi
  exact hfold _ 0 (Nat.two_pow_pos _)

/-- Canonical representative of the `D₂`-orbit of site bitmask `sm`. -/
def canonSiteMask (Lx Ly : ℕ) (sm : ℕ) : ℕ :=
  min (min sm (flipSiteMask Lx Ly 1 sm))
      (min (flipSiteMask Lx Ly 2 sm) (flipSiteMask Lx Ly 3 sm))

/-- Multiplicity (size) of the `D₂`-orbit of site bitmask `sm` (`1`, `2`, or `4`). -/
def siteOrbitMult (Lx Ly : ℕ) (sm : ℕ) : ℕ :=
  let m1 := flipSiteMask Lx Ly 1 sm
  let m2 := flipSiteMask Lx Ly 2 sm
  let m3 := flipSiteMask Lx Ly 3 sm
  1 + (if m1 == sm then 0 else 1)
    + (if m2 == sm || m2 == m1 then 0 else 1)
    + (if m3 == sm || m3 == m1 || m3 == m2 then 0 else 1)

theorem flipSiteMask_zero {Lx Ly : ℕ} {sm : ℕ} (hsm : sm < 2 ^ (Lx * Ly)) :
    flipSiteMask Lx Ly 0 sm = sm := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < Lx * Ly
  · have hLx : 0 < Lx := by
      by_contra h0; push Not at h0
      have : Lx = 0 := by omega
      subst this; simp at hk
    let v : TileSite Lx Ly := (⟨k % Lx, Nat.mod_lt _ hLx⟩, ⟨k / Lx, Nat.div_lt_of_lt_mul hk⟩)
    have hv : siteIdx v = k := by
      unfold siteIdx; dsimp [v]; have h := Nat.div_add_mod k Lx; rw [Nat.mul_comm] at h; exact h
    rw [← hv, testBit_flipSiteMask]; rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (flipSiteMask_lt 0 sm) (Nat.pow_le_pow_right (by norm_num) (by omega : Lx * Ly ≤ k))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hsm (Nat.pow_le_pow_right (by norm_num) (by omega : Lx * Ly ≤ k)))]

theorem flipSiteMask_mul {Lx Ly : ℕ} (f₁ f₂ : Fin 4) {sm : ℕ} (hsm : sm < 2 ^ (Lx * Ly)) :
    flipSiteMask Lx Ly f₁ (flipSiteMask Lx Ly f₂ sm) = flipSiteMask Lx Ly (d2Mul f₁ f₂) sm := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < Lx * Ly
  · have hLx : 0 < Lx := by
      by_contra h0; push Not at h0
      have : Lx = 0 := by omega
      subst this; simp at hk
    let v : TileSite Lx Ly := (⟨k % Lx, Nat.mod_lt _ hLx⟩, ⟨k / Lx, Nat.div_lt_of_lt_mul hk⟩)
    have hv : siteIdx v = k := by
      unfold siteIdx; dsimp [v]; have h := Nat.div_add_mod k Lx; rw [Nat.mul_comm] at h; exact h
    rw [← hv, testBit_flipSiteMask, testBit_flipSiteMask, testBit_flipSiteMask,
      d2SiteFlip_mul, d2Mul_comm]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (flipSiteMask_lt f₁ _) (Nat.pow_le_pow_right (by norm_num) (by omega : Lx * Ly ≤ k))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (flipSiteMask_lt _ sm) (Nat.pow_le_pow_right (by norm_num) (by omega : Lx * Ly ≤ k)))]

/-- Exact `D₂`-orbit collapsing theorem for any `D₂`-invariant function `F : Fin (2^(Lx*Ly)) → ℝ`! -/
theorem sum_fin_D2_reduced {Lx Ly : ℕ} (F : Fin (2 ^ (Lx * Ly)) → ℝ)
    (hF : ∀ (f : Fin 4) (sm : Fin (2 ^ (Lx * Ly))),
      F ⟨flipSiteMask Lx Ly f sm.val, flipSiteMask_lt f sm.val⟩ = F sm) :
    ∑ sm : Fin (2 ^ (Lx * Ly)), F sm =
    ∑ sm : Fin (2 ^ (Lx * Ly)),
      if canonSiteMask Lx Ly sm.val = sm.val then (siteOrbitMult Lx Ly sm.val : ℝ) * F sm else 0 := by
  let orb : Fin (2 ^ (Lx * Ly)) → Finset (Fin (2 ^ (Lx * Ly))) := fun sm ↦
    Finset.univ.image fun f : Fin 4 ↦ ⟨flipSiteMask Lx Ly f sm.val, flipSiteMask_lt f sm.val⟩
  have hcanon_eq : ∀ (f : Fin 4) (sm : Fin (2 ^ (Lx * Ly))),
      canonSiteMask Lx Ly (flipSiteMask Lx Ly f sm.val) = canonSiteMask Lx Ly sm.val := by
    intro f sm
    unfold canonSiteMask
    rw [flipSiteMask_mul 1 f sm.isLt, flipSiteMask_mul 2 f sm.isLt, flipSiteMask_mul 3 f sm.isLt]
    have h0 : flipSiteMask Lx Ly 0 sm.val = sm.val := flipSiteMask_zero sm.isLt
    fin_cases f <;> simp [d2Mul, h0, min_comm, min_assoc]
  have hcanon_lt : ∀ sm : Fin (2 ^ (Lx * Ly)), canonSiteMask Lx Ly sm.val < 2 ^ (Lx * Ly) := by
    intro sm; unfold canonSiteMask
    exact lt_of_le_of_lt (min_le_of_left_le (min_le_left _ _)) sm.isLt
  let toCanon : Fin (2 ^ (Lx * Ly)) → Fin (2 ^ (Lx * Ly)) := fun sm ↦
    ⟨canonSiteMask Lx Ly sm.val, hcanon_lt sm⟩
  have hmem_orb : ∀ sm : Fin (2 ^ (Lx * Ly)), toCanon sm ∈ orb sm := by
    intro sm
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and, toCanon]
    unfold canonSiteMask
    by_cases h1 : min sm.val (flipSiteMask Lx Ly 1 sm.val) ≤ min (flipSiteMask Lx Ly 2 sm.val) (flipSiteMask Lx Ly 3 sm.val)
    · by_cases h2 : sm.val ≤ flipSiteMask Lx Ly 1 sm.val
      · exact ⟨0, Fin.ext (by dsimp; rw [min_eq_left h1, min_eq_left h2, flipSiteMask_zero sm.isLt])⟩
      · exact ⟨1, Fin.ext (by dsimp; rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)])⟩
    · by_cases h2 : flipSiteMask Lx Ly 2 sm.val ≤ flipSiteMask Lx Ly 3 sm.val
      · exact ⟨2, Fin.ext (by dsimp; rw [min_eq_right (le_of_not_ge h1), min_eq_left h2])⟩
      · exact ⟨3, Fin.ext (by dsimp; rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)])⟩
  have hF_canon : ∀ sm : Fin (2 ^ (Lx * Ly)), F sm = F (toCanon sm) := by
    intro sm
    obtain ⟨f, hf⟩ := Finset.mem_image.mp (hmem_orb sm)
    rw [← hf.2, hF f sm]
  -- Group `∑ sm, F sm` by fiber `toCanon sm = c`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := toCanon) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : canonSiteMask Lx Ly c.val = c.val
  · simp only [hc, ↓reduceIte]
    have hfiber : (Finset.univ.filter fun sm : Fin (2 ^ (Lx * Ly)) ↦ toCanon sm = c) = orb c := by
      ext sm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orb, Finset.mem_image]
      constructor
      · intro htc
        obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (hmem_orb sm)
        refine ⟨f, ?_⟩
        have h1 : (⟨flipSiteMask Lx Ly f sm.val, flipSiteMask_lt f sm.val⟩ : Fin _) = c := hf.trans htc
        ext; dsimp
        have h2 := congrArg Fin.val h1
        dsimp at h2
        rw [← h2, flipSiteMask_mul f f sm.isLt, d2Mul_self, flipSiteMask_zero sm.isLt]
      · rintro ⟨f, rfl⟩
        exact Fin.ext (by dsimp [toCanon]; rw [hcanon_eq f c, hc])
    rw [hfiber]
    have hconst : ∀ sm ∈ orb c, F sm = F c := by
      intro sm hsm
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hsm
      exact hF f c
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Prove `(orb c).card = siteOrbitMult Lx Ly c.val`
    have h0 : (⟨flipSiteMask Lx Ly 0 c.val, flipSiteMask_lt 0 c.val⟩ : Fin (2 ^ (Lx * Ly))) = c :=
      Fin.ext (flipSiteMask_zero c.isLt)
    let x1 : Fin (2 ^ (Lx * Ly)) := ⟨flipSiteMask Lx Ly 1 c.val, flipSiteMask_lt 1 c.val⟩
    let x2 : Fin (2 ^ (Lx * Ly)) := ⟨flipSiteMask Lx Ly 2 c.val, flipSiteMask_lt 2 c.val⟩
    let x3 : Fin (2 ^ (Lx * Ly)) := ⟨flipSiteMask Lx Ly 3 c.val, flipSiteMask_lt 3 c.val⟩
    have horb_eq : orb c = {c, x1, x2, x3} := by
      ext y; simp only [orb, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨f, rfl⟩; fin_cases f
        · left; exact h0
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; rfl
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, h0⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    rw [horb_eq]
    unfold siteOrbitMult
    have hcard_nat : ({c, x1, x2, x3} : Finset (Fin (2 ^ (Lx * Ly)))).card =
        1 + (if x1.val == c.val then 0 else 1)
          + (if x2.val == c.val || x2.val == x1.val then 0 else 1)
          + (if x3.val == c.val || x3.val == x1.val || x3.val == x2.val then 0 else 1) := by
      have hcomm : ({c, x1, x2, x3} : Finset _) = insert x3 (insert x2 (insert x1 {c})) := by
        ext z; simp [or_comm, or_assoc]
      rw [hcomm]
      have hstep : ∀ (a : Fin (2 ^ (Lx * Ly))) (S : Finset (Fin (2 ^ (Lx * Ly)))),
          (insert a S).card = S.card + if a ∈ S then 0 else 1 := by
        intro a S; by_cases h : a ∈ S
        · rw [Finset.insert_eq_of_mem h]; simp [h]
        · rw [Finset.card_insert_of_notMem h]; simp [h]
      rw [hstep, hstep, hstep, Finset.card_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Bool.or_eq_true, beq_iff_eq]
      have hite : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P ↔ Q) → (if P then 0 else 1) = (if Q then 0 else 1) := by
        intro P Q _ _ hpq; by_cases hp : P <;> simp [hp, hpq.mp, mt hpq.mpr]
      have h2 : (if x2.val = x1.val ∨ x2.val = c.val then 0 else 1) =
          (if x2.val = c.val ∨ x2.val = x1.val then 0 else 1) := hite (by tauto)
      have h3 : (if x3.val = x2.val ∨ x3.val = x1.val ∨ x3.val = c.val then 0 else 1) =
          (if (x3.val = c.val ∨ x3.val = x1.val) ∨ x3.val = x2.val then 0 else 1) := hite (by tauto)
      rw [h2, h3]
    exact_mod_cast hcard_nat
  · simp only [hc, ↓reduceIte]
    have hempty : (Finset.univ.filter fun sm : Fin (2 ^ (Lx * Ly)) ↦ toCanon sm = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro sm _ htc
      have h1 : canonSiteMask Lx Ly sm.val = c.val := congrArg Fin.val htc
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (hmem_orb sm)
      have h2 : flipSiteMask Lx Ly f sm.val = c.val := (congrArg Fin.val hf).trans h1
      have h3 := hcanon_eq f sm
      rw [h2, h1] at h3
      exact hc h3
    rw [hempty, Finset.sum_empty]

end D2SiteReduction

end SquareSite.Upper.TileMaster
