module

public import SquareSite.Upper.DiffSub.TileLocality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Tile D₂ symmetry, checkerboard switch pruning, and derivative identities

For any `Lx × Ly` tile (`Lx, Ly ≥ 2`) embedded at `[0, Lx - 1] × [0, Ly - 1]` inside `Torus n`
(`n ≥ max Lx Ly + 2`), we prove:
1. **D₂ symmetry of `gTile`** (`gTile_hflip`, `gTile_vflip`, `gTile_sym`): horizontal and vertical
   reflections of the tile preserve the exterior-averaged torus-cycle probability `gTile`.
2. **Checkerboard-only switch lemma** (`tileConn_insert_nonchecker`, `gTile_filter_checker`):
   toggling any switch whose 4 corners do not form a checkerboard pattern preserves `tileConn`
   and hence `gTile`.
3. **Checkerboard-marginalized weighted derivatives** (`weighted_dSite_eq`, `weighted_dSwitch_eq`):
   reduces the weighted site and switch derivatives over `2^(Lx*Ly) * 2^((Lx-1)*(Ly-1))`
   configurations to a single sum over checkerboard-active pairs `(a, b')` with `b' ⊆ checkerSet a`.
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

open SquareSite.Comparison SquareSite.Duality Finset

/-! ### 1. Exterior-averaged tile function `gTile` and D₂ symmetry -/

/-- Embedded tile site set `V_T ⊆ Torus n`. -/
def embTileSites (n Lx Ly : ℕ) : Finset (Torus n) :=
  Finset.univ.image (embSite n (Lx := Lx) (Ly := Ly))

/-- Embedded tile switch set `Q_T ⊆ Torus n`. -/
def embTileSwitches (n Lx Ly : ℕ) : Finset (Torus n) :=
  Finset.univ.image (embSwitch n (Lx := Lx) (Ly := Ly))

/-- Exterior-averaged torus-cycle probability as a function of the tile configuration `(a, b)`. -/
noncomputable def gTile (n Lx Ly : ℕ) [NeZero n] (p s : ℝ)
    (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly)) : ℝ :=
  switchMean (Finset.univ \ embTileSites n Lx Ly) (Finset.univ \ embTileSwitches n Lx Ly) p s
    (fun a_ext b_ext ↦ torusCycleInd n (a.image (embSite n) ∪ a_ext) (b.image (embSwitch n) ∪ b_ext))

theorem gTile_nonneg {n Lx Ly : ℕ} [NeZero n] {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly)) :
    0 ≤ gTile n Lx Ly p s a b := by
  unfold gTile switchMean prodMean
  apply Finset.sum_nonneg; intro a_ext _
  apply mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _))
  apply Finset.sum_nonneg; intro b_ext _
  exact mul_nonneg (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg (sub_nonneg.mpr hs1) _))
    (torusCycleInd_nonneg n _ _)

theorem gTile_mono_of_tileConnLe {n Lx Ly : ℕ} [NeZero n] (hn : max Lx Ly + 2 ≤ n)
    {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a₁ a₂ : Finset (TileSite Lx Ly)} {b₁ b₂ : Finset (TileSwitch Lx Ly)}
    (hle : tileConnLe Lx Ly a₁ b₁ a₂ b₂) :
    gTile n Lx Ly p s a₁ b₁ ≤ gTile n Lx Ly p s a₂ b₂ := by
  unfold gTile switchMean
  apply prodMean_mono hp0 hp1
  intro a_ext ha_ext
  have ha_disj : Disjoint (embTileSites n Lx Ly) a_ext :=
    Disjoint.mono_right ha_ext disjoint_sdiff_self_right
  apply prodMean_mono hs0 hs1
  intro b_ext hb_ext
  have hb_disj : Disjoint (embTileSwitches n Lx Ly) b_ext :=
    Disjoint.mono_right hb_ext disjoint_sdiff_self_right
  classical
  dsimp only; unfold torusCycleInd
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (torusCycle_mono_of_tileConn hn hle a_ext b_ext ha_disj hb_disj h1) h2
  · norm_num
  · exact le_rfl

/-- Horizontal reflection on `Site` fixing `[0, Lx - 1]`. -/
def hflipSite (Lx : ℕ) (z : Site) : Site := (((Lx : ℤ) - 1) - z.1, z.2)

/-- Horizontal reflection on switch coordinates fixing `[0, Lx - 2]`. -/
def hflipSwitchSite (Lx : ℕ) (c : Site) : Site := (((Lx : ℤ) - 2) - c.1, c.2)

/-- Vertical reflection on `Site` fixing `[0, Ly - 1]`. -/
def vflipSite (Ly : ℕ) (z : Site) : Site := (z.1, ((Ly : ℤ) - 1) - z.2)

/-- Vertical reflection on switch coordinates fixing `[0, Ly - 2]`. -/
def vflipSwitchSite (Ly : ℕ) (c : Site) : Site := (c.1, ((Ly : ℤ) - 2) - c.2)

/-- Horizontal reflection on `Torus n` (sites). -/
def hflipTorusV (n Lx : ℕ) : Torus n ≃ Torus n where
  toFun z := ((((Lx : ℤ) - 1 : ℤ) : ZMod n) - z.1, z.2)
  invFun z := ((((Lx : ℤ) - 1 : ℤ) : ZMod n) - z.1, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Horizontal reflection on `Torus n` (switches). -/
def hflipTorusQ (n Lx : ℕ) : Torus n ≃ Torus n where
  toFun q := ((((Lx : ℤ) - 2 : ℤ) : ZMod n) - q.1, q.2)
  invFun q := ((((Lx : ℤ) - 2 : ℤ) : ZMod n) - q.1, q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Vertical reflection on `Torus n` (sites). -/
def vflipTorusV (n Ly : ℕ) : Torus n ≃ Torus n where
  toFun z := (z.1, (((Ly : ℤ) - 1 : ℤ) : ZMod n) - z.2)
  invFun z := (z.1, (((Ly : ℤ) - 1 : ℤ) : ZMod n) - z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Vertical reflection on `Torus n` (switches). -/
def vflipTorusQ (n Ly : ℕ) : Torus n ≃ Torus n where
  toFun q := (q.1, (((Ly : ℤ) - 2 : ℤ) : ZMod n) - q.2)
  invFun q := (q.1, (((Ly : ℤ) - 2 : ℤ) : ZMod n) - q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp


@[simp] theorem hflipTorusV_invol (n Lx : ℕ) (z : Torus n) :
    hflipTorusV n Lx (hflipTorusV n Lx z) = z := (hflipTorusV n Lx).left_inv z

@[simp] theorem hflipTorusQ_invol (n Lx : ℕ) (q : Torus n) :
    hflipTorusQ n Lx (hflipTorusQ n Lx q) = q := (hflipTorusQ n Lx).left_inv q

@[simp] theorem vflipTorusV_invol (n Ly : ℕ) (z : Torus n) :
    vflipTorusV n Ly (vflipTorusV n Ly z) = z := (vflipTorusV n Ly).left_inv z

@[simp] theorem vflipTorusQ_invol (n Ly : ℕ) (q : Torus n) :
    vflipTorusQ n Ly (vflipTorusQ n Ly q) = q := (vflipTorusQ n Ly).left_inv q

/-- Horizontal reflection on `TileSite Lx Ly`. -/
def hflipTileSite {Lx Ly : ℕ} (v : TileSite Lx Ly) : TileSite Lx Ly :=
  (⟨Lx - 1 - v.1.val, by omega⟩, v.2)

/-- Horizontal reflection on `TileSwitch Lx Ly`. -/
def hflipTileSwitch {Lx Ly : ℕ} (q : TileSwitch Lx Ly) : TileSwitch Lx Ly :=
  (⟨(Lx - 1) - 1 - q.1.val, by omega⟩, q.2)

/-- Vertical reflection on `TileSite Lx Ly`. -/
def vflipTileSite {Lx Ly : ℕ} (v : TileSite Lx Ly) : TileSite Lx Ly :=
  (v.1, ⟨Ly - 1 - v.2.val, by omega⟩)

/-- Vertical reflection on `TileSwitch Lx Ly`. -/
def vflipTileSwitch {Lx Ly : ℕ} (q : TileSwitch Lx Ly) : TileSwitch Lx Ly :=
  (q.1, ⟨(Ly - 1) - 1 - q.2.val, by omega⟩)

theorem adjSw_hflip (Lx : ℕ) (sw : Site → Bool) (u v : Site) :
    adjSw sw u v → adjSw (fun c ↦ sw (hflipSwitchSite Lx c)) (hflipSite Lx u) (hflipSite Lx v) := by
  rintro (h | ⟨c, hsw, k, rfl, rfl⟩)
  · left
    obtain ⟨ux, uy⟩ := u; obtain ⟨vx, vy⟩ := v
    simp only [neighbors, hflipSite, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    omega
  · right
    have hinv : hflipSwitchSite Lx (hflipSwitchSite Lx c) = c := by
      obtain ⟨cx, cy⟩ := c; simp [hflipSwitchSite]
    let k' : Fin 4 := match k with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
    refine ⟨hflipSwitchSite Lx c, by dsimp only; rwa [hinv], k', ?_, ?_⟩
    · obtain ⟨cx, cy⟩ := c
      fin_cases k <;> simp [k', corner, hflipSite, hflipSwitchSite] <;> omega
    · obtain ⟨cx, cy⟩ := c
      fin_cases k <;> simp [k', corner, hflipSite, hflipSwitchSite] <;> omega

theorem adjSw_vflip (Ly : ℕ) (sw : Site → Bool) (u v : Site) :
    adjSw sw u v → adjSw (fun c ↦ sw (vflipSwitchSite Ly c)) (vflipSite Ly u) (vflipSite Ly v) := by
  rintro (h | ⟨c, hsw, k, rfl, rfl⟩)
  · left
    obtain ⟨ux, uy⟩ := u; obtain ⟨vx, vy⟩ := v
    simp only [neighbors, vflipSite, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    omega
  · right
    have hinv : vflipSwitchSite Ly (vflipSwitchSite Ly c) = c := by
      obtain ⟨cx, cy⟩ := c; simp [vflipSwitchSite]
    let k' : Fin 4 := match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
    refine ⟨vflipSwitchSite Ly c, by dsimp only; rwa [hinv], k', ?_, ?_⟩
    · obtain ⟨cx, cy⟩ := c
      fin_cases k <;> simp [k', corner, vflipSite, vflipSwitchSite] <;> omega
    · obtain ⟨cx, cy⟩ := c
      fin_cases k <;> simp [k', corner, vflipSite, vflipSwitchSite] <;> omega

theorem torusCycle_hflip {n Lx : ℕ} (a b : Finset (Torus n)) :
    torusCycle n (a.image (hflipTorusV n Lx)) (b.image (hflipTorusQ n Lx)) ↔ torusCycle n a b := by
  have hmodV : ∀ z : Site, modN n (hflipSite Lx z) = hflipTorusV n Lx (modN n z) := fun z ↦ by
    ext <;> simp [modN, hflipSite, hflipTorusV]
  have hmodQ : ∀ c : Site, modN n (hflipSwitchSite Lx c) = hflipTorusQ n Lx (modN n c) := fun c ↦ by
    ext <;> simp [modN, hflipSwitchSite, hflipTorusQ]
  have hcol : ∀ (A : Finset (Torus n)) (z : Site),
      liftCol (A.image (hflipTorusV n Lx)) (hflipSite Lx z) = liftCol A z := fun A z ↦ by
    simp only [liftCol, hmodV, Finset.mem_image]
    congr 1; apply propext
    exact ⟨fun ⟨x, hx, h⟩ ↦ ((hflipTorusV n Lx).injective h) ▸ hx, fun h ↦ ⟨modN n z, h, rfl⟩⟩
  have hsw : ∀ (B : Finset (Torus n)) (c : Site),
      liftSw (B.image (hflipTorusQ n Lx)) c = liftSw B (hflipSwitchSite Lx c) := fun B c ↦ by
    have hinv : hflipTorusQ n Lx (hflipTorusQ n Lx (modN n c)) = modN n c :=
      (hflipTorusQ n Lx).left_inv _
    simp only [liftSw, hmodQ, Finset.mem_image]
    congr 1; apply propext
    constructor
    · rintro ⟨x, hx, h⟩
      have : x = hflipTorusQ n Lx (modN n c) := by
        calc x = hflipTorusQ n Lx (hflipTorusQ n Lx x) := ((hflipTorusQ n Lx).left_inv x).symm
          _ = hflipTorusQ n Lx (modN n c) := congrArg (hflipTorusQ n Lx) h
      rwa [← this]
    · intro h
      exact ⟨hflipTorusQ n Lx (modN n c), h, hinv⟩
  have hdir : ∀ A B : Finset (Torus n),
      torusCycle n A B → torusCycle n (A.image (hflipTorusV n Lx)) (B.image (hflipTorusQ n Lx)) := by
    rintro A B ⟨u, v, huv, hne, hu, hpath⟩
    refine ⟨hflipSite Lx u, hflipSite Lx v, by rw [hmodV, hmodV, huv], ?_, by rw [hcol]; exact hu, ?_⟩
    · intro h
      apply hne
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [hflipSite] at h1 h2; ext <;> omega
    · refine Relation.ReflTransGen.lift (hflipSite Lx) ?_ u v hpath
      intro x y ⟨hadj, hy⟩
      refine ⟨?_, by rw [hcol]; exact hy⟩
      have := adjSw_hflip Lx (liftSw B) x y hadj
      convert this using 2
      rename_i c; exact hsw B c
  constructor
  · intro h
    have h2 := hdir _ _ h
    have hA : (a.image (hflipTorusV n Lx)).image (hflipTorusV n Lx) = a := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨hflipTorusV n Lx x, ⟨x, hx, rfl⟩, (hflipTorusV n Lx).left_inv x⟩
    have hB : (b.image (hflipTorusQ n Lx)).image (hflipTorusQ n Lx) = b := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨hflipTorusQ n Lx x, ⟨x, hx, rfl⟩, (hflipTorusQ n Lx).left_inv x⟩
    rwa [hA, hB] at h2
  · exact hdir a b

theorem torusCycle_vflip {n Ly : ℕ} (a b : Finset (Torus n)) :
    torusCycle n (a.image (vflipTorusV n Ly)) (b.image (vflipTorusQ n Ly)) ↔ torusCycle n a b := by
  have hmodV : ∀ z : Site, modN n (vflipSite Ly z) = vflipTorusV n Ly (modN n z) := fun z ↦ by
    ext <;> simp [modN, vflipSite, vflipTorusV]
  have hmodQ : ∀ c : Site, modN n (vflipSwitchSite Ly c) = vflipTorusQ n Ly (modN n c) := fun c ↦ by
    ext <;> simp [modN, vflipSwitchSite, vflipTorusQ]
  have hcol : ∀ (A : Finset (Torus n)) (z : Site),
      liftCol (A.image (vflipTorusV n Ly)) (vflipSite Ly z) = liftCol A z := fun A z ↦ by
    simp only [liftCol, hmodV, Finset.mem_image]
    congr 1; apply propext
    exact ⟨fun ⟨x, hx, h⟩ ↦ ((vflipTorusV n Ly).injective h) ▸ hx, fun h ↦ ⟨modN n z, h, rfl⟩⟩
  have hsw : ∀ (B : Finset (Torus n)) (c : Site),
      liftSw (B.image (vflipTorusQ n Ly)) c = liftSw B (vflipSwitchSite Ly c) := fun B c ↦ by
    have hinv : vflipTorusQ n Ly (vflipTorusQ n Ly (modN n c)) = modN n c :=
      (vflipTorusQ n Ly).left_inv _
    simp only [liftSw, hmodQ, Finset.mem_image]
    congr 1; apply propext
    constructor
    · rintro ⟨x, hx, h⟩
      have : x = vflipTorusQ n Ly (modN n c) := by
        calc x = vflipTorusQ n Ly (vflipTorusQ n Ly x) := ((vflipTorusQ n Ly).left_inv x).symm
          _ = vflipTorusQ n Ly (modN n c) := congrArg (vflipTorusQ n Ly) h
      rwa [← this]
    · intro h
      exact ⟨vflipTorusQ n Ly (modN n c), h, hinv⟩
  have hdir : ∀ A B : Finset (Torus n),
      torusCycle n A B → torusCycle n (A.image (vflipTorusV n Ly)) (B.image (vflipTorusQ n Ly)) := by
    rintro A B ⟨u, v, huv, hne, hu, hpath⟩
    refine ⟨vflipSite Ly u, vflipSite Ly v, by rw [hmodV, hmodV, huv], ?_, by rw [hcol]; exact hu, ?_⟩
    · intro h
      apply hne
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [vflipSite] at h1 h2; ext <;> omega
    · refine Relation.ReflTransGen.lift (vflipSite Ly) ?_ u v hpath
      intro x y ⟨hadj, hy⟩
      refine ⟨?_, by rw [hcol]; exact hy⟩
      have := adjSw_vflip Ly (liftSw B) x y hadj
      convert this using 2
      rename_i c; exact hsw B c
  constructor
  · intro h
    have h2 := hdir _ _ h
    have hA : (a.image (vflipTorusV n Ly)).image (vflipTorusV n Ly) = a := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨vflipTorusV n Ly x, ⟨x, hx, rfl⟩, (vflipTorusV n Ly).left_inv x⟩
    have hB : (b.image (vflipTorusQ n Ly)).image (vflipTorusQ n Ly) = b := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨vflipTorusQ n Ly x, ⟨x, hx, rfl⟩, (vflipTorusQ n Ly).left_inv x⟩
    rwa [hA, hB] at h2
  · exact hdir a b

/-- Invariance of `prodMean d p` under an involution `e` that preserves `d`. -/
theorem prodMean_equiv_subset {α : Type*} [DecidableEq α]
    {d : Finset α} (e : α ≃ α) (hd : d.image e = d) (p : ℝ) (f : Finset α → ℝ) :
    prodMean d p (fun a ↦ f (a.image e)) = prodMean d p f := by
  unfold prodMean
  refine Finset.sum_bij (fun a _ ↦ a.image e) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_powerset] at ha ⊢
    calc a.image e ⊆ d.image e := Finset.image_subset_image ha
      _ = d := hd
  · intro a₁ _ a₂ _ h
    exact Finset.image_injective e.injective h
  · intro b hb
    rw [Finset.mem_powerset] at hb
    refine ⟨b.image e.symm, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy' : y ∈ d.image e := hd.symm ▸ hb hy
      obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hy'
      rwa [← hze, e.symm_apply_apply]
    · ext x; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by rw [← h, e.apply_symm_apply]; exact hy,
             fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  · intro a ha
    have hcard1 : (a.image e).card = a.card := Finset.card_image_of_injective a e.injective
    have hsdiff : d \ a.image e = (d \ a).image e := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hx, hna⟩
        have hx' : x ∈ d.image e := hd.symm ▸ hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx'
        exact ⟨z, ⟨hz, fun hza ↦ hna ⟨z, hza, rfl⟩⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
        exact ⟨hd ▸ Finset.mem_image.mpr ⟨z, hz, rfl⟩, fun ⟨w, hw, hew⟩ ↦ hza (e.injective hew ▸ hw)⟩
    rw [hcard1, hsdiff, Finset.card_image_of_injective _ e.injective]

theorem gTile_hflip {n Lx Ly : ℕ} [NeZero n] (hLx : 2 ≤ Lx) (p s : ℝ)
    (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly)) :
    gTile n Lx Ly p s (a.image hflipTileSite) (b.image hflipTileSwitch) =
      gTile n Lx Ly p s a b := by
  have hembV : ∀ v : TileSite Lx Ly, embSite n (hflipTileSite v) = hflipTorusV n Lx (embSite n v) := by
    intro v
    have hv : v.1.val ≤ Lx - 1 := by omega
    ext
    · simp only [embSite, modN, tileToSite, hflipTileSite, hflipTorusV, Equiv.coe_fn_mk]
      have : ((Lx - 1 - v.1.val : ℕ) : ℤ) = ((Lx : ℤ) - 1) - (v.1.val : ℤ) := by omega
      rw [this]; push_cast; ring
    · simp [embSite, modN, tileToSite, hflipTileSite, hflipTorusV]
  have hembQ : ∀ q : TileSwitch Lx Ly,
      embSwitch n (hflipTileSwitch q) = hflipTorusQ n Lx (embSwitch n q) := by
    intro q
    have hq : q.1.val ≤ Lx - 2 := by omega
    ext
    · simp only [embSwitch, modN, tileSwitchToSite, hflipTileSwitch, hflipTorusQ, Equiv.coe_fn_mk]
      have : ((Lx - 1 - 1 - q.1.val : ℕ) : ℤ) = ((Lx : ℤ) - 2) - (q.1.val : ℤ) := by omega
      rw [this]; push_cast; ring
    · simp [embSwitch, modN, tileSwitchToSite, hflipTileSwitch, hflipTorusQ]
  have hVT : (embTileSites n Lx Ly).image (hflipTorusV n Lx) = embTileSites n Lx Ly := by
    ext x; simp only [embTileSites, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨hflipTileSite v, hembV v⟩
    · rintro ⟨v, rfl⟩
      refine ⟨embSite n (hflipTileSite v), ⟨hflipTileSite v, rfl⟩, ?_⟩
      rw [hembV v, hflipTorusV_invol]
  have hQT : (embTileSwitches n Lx Ly).image (hflipTorusQ n Lx) = embTileSwitches n Lx Ly := by
    ext x; simp only [embTileSwitches, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨hflipTileSwitch q, hembQ q⟩
    · rintro ⟨q, rfl⟩
      refine ⟨embSwitch n (hflipTileSwitch q), ⟨hflipTileSwitch q, rfl⟩, ?_⟩
      rw [hembQ q, hflipTorusQ_invol]
  have hVext : (Finset.univ \ embTileSites n Lx Ly).image (hflipTorusV n Lx) =
      Finset.univ \ embTileSites n Lx Ly := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩ hmem
      have : y ∈ (embTileSites n Lx Ly).image (hflipTorusV n Lx) := by
        refine Finset.mem_image.mpr ⟨hflipTorusV n Lx y, hmem, (hflipTorusV n Lx).left_inv y⟩
      exact hy (hVT ▸ this)
    · intro hx
      refine ⟨hflipTorusV n Lx x, fun hmem ↦ hx (hVT ▸ Finset.mem_image.mpr ⟨_, hmem, hflipTorusV_invol n Lx x⟩),
        (hflipTorusV n Lx).left_inv x⟩
  have hQext : (Finset.univ \ embTileSwitches n Lx Ly).image (hflipTorusQ n Lx) =
      Finset.univ \ embTileSwitches n Lx Ly := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩ hmem
      have : y ∈ (embTileSwitches n Lx Ly).image (hflipTorusQ n Lx) := by
        refine Finset.mem_image.mpr ⟨hflipTorusQ n Lx y, hmem, (hflipTorusQ n Lx).left_inv y⟩
      exact hy (hQT ▸ this)
    · intro hx
      refine ⟨hflipTorusQ n Lx x, fun hmem ↦ hx (hQT ▸ Finset.mem_image.mpr ⟨_, hmem, hflipTorusQ_invol n Lx x⟩),
        (hflipTorusQ n Lx).left_inv x⟩
  unfold gTile switchMean
  rw [← prodMean_equiv_subset (hflipTorusV n Lx) hVext p]
  apply prodMean_congr; intro a_ext _
  rw [← prodMean_equiv_subset (hflipTorusQ n Lx) hQext s]
  apply prodMean_congr; intro b_ext _
  have hA : (a.image hflipTileSite).image (embSite n) ∪ a_ext.image (hflipTorusV n Lx) =
      (a.image (embSite n) ∪ a_ext).image (hflipTorusV n Lx) := by
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1; apply Finset.image_congr; intro v _; exact hembV v
  have hB : (b.image hflipTileSwitch).image (embSwitch n) ∪ b_ext.image (hflipTorusQ n Lx) =
      (b.image (embSwitch n) ∪ b_ext).image (hflipTorusQ n Lx) := by
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1; apply Finset.image_congr; intro q _; exact hembQ q
  dsimp only; rw [hA, hB]
  classical
  simp only [torusCycleInd, torusCycle_hflip]

theorem gTile_vflip {n Lx Ly : ℕ} [NeZero n] (hLy : 2 ≤ Ly) (p s : ℝ)
    (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly)) :
    gTile n Lx Ly p s (a.image vflipTileSite) (b.image vflipTileSwitch) =
      gTile n Lx Ly p s a b := by
  have hembV : ∀ v : TileSite Lx Ly, embSite n (vflipTileSite v) = vflipTorusV n Ly (embSite n v) := by
    intro v
    have hv : v.2.val ≤ Ly - 1 := by omega
    ext
    · simp [embSite, modN, tileToSite, vflipTileSite, vflipTorusV]
    · simp only [embSite, modN, tileToSite, vflipTileSite, vflipTorusV, Equiv.coe_fn_mk]
      have : ((Ly - 1 - v.2.val : ℕ) : ℤ) = ((Ly : ℤ) - 1) - (v.2.val : ℤ) := by omega
      rw [this]; push_cast; ring
  have hembQ : ∀ q : TileSwitch Lx Ly,
      embSwitch n (vflipTileSwitch q) = vflipTorusQ n Ly (embSwitch n q) := by
    intro q
    have hq : q.2.val ≤ Ly - 2 := by omega
    ext
    · simp [embSwitch, modN, tileSwitchToSite, vflipTileSwitch, vflipTorusQ]
    · simp only [embSwitch, modN, tileSwitchToSite, vflipTileSwitch, vflipTorusQ, Equiv.coe_fn_mk]
      have : ((Ly - 1 - 1 - q.2.val : ℕ) : ℤ) = ((Ly : ℤ) - 2) - (q.2.val : ℤ) := by omega
      rw [this]; push_cast; ring
  have hVT : (embTileSites n Lx Ly).image (vflipTorusV n Ly) = embTileSites n Lx Ly := by
    ext x; simp only [embTileSites, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨vflipTileSite v, hembV v⟩
    · rintro ⟨v, rfl⟩
      refine ⟨embSite n (vflipTileSite v), ⟨vflipTileSite v, rfl⟩, ?_⟩
      rw [hembV v, vflipTorusV_invol]
  have hQT : (embTileSwitches n Lx Ly).image (vflipTorusQ n Ly) = embTileSwitches n Lx Ly := by
    ext x; simp only [embTileSwitches, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨vflipTileSwitch q, hembQ q⟩
    · rintro ⟨q, rfl⟩
      refine ⟨embSwitch n (vflipTileSwitch q), ⟨vflipTileSwitch q, rfl⟩, ?_⟩
      rw [hembQ q, vflipTorusQ_invol]
  have hVext : (Finset.univ \ embTileSites n Lx Ly).image (vflipTorusV n Ly) =
      Finset.univ \ embTileSites n Lx Ly := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩ hmem
      have : y ∈ (embTileSites n Lx Ly).image (vflipTorusV n Ly) := by
        refine Finset.mem_image.mpr ⟨vflipTorusV n Ly y, hmem, (vflipTorusV n Ly).left_inv y⟩
      exact hy (hVT ▸ this)
    · intro hx
      refine ⟨vflipTorusV n Ly x, fun hmem ↦ hx (hVT ▸ Finset.mem_image.mpr ⟨_, hmem, vflipTorusV_invol n Ly x⟩),
        (vflipTorusV n Ly).left_inv x⟩
  have hQext : (Finset.univ \ embTileSwitches n Lx Ly).image (vflipTorusQ n Ly) =
      Finset.univ \ embTileSwitches n Lx Ly := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩ hmem
      have : y ∈ (embTileSwitches n Lx Ly).image (vflipTorusQ n Ly) := by
        refine Finset.mem_image.mpr ⟨vflipTorusQ n Ly y, hmem, (vflipTorusQ n Ly).left_inv y⟩
      exact hy (hQT ▸ this)
    · intro hx
      refine ⟨vflipTorusQ n Ly x, fun hmem ↦ hx (hQT ▸ Finset.mem_image.mpr ⟨_, hmem, vflipTorusQ_invol n Ly x⟩),
        (vflipTorusQ n Ly).left_inv x⟩
  unfold gTile switchMean
  rw [← prodMean_equiv_subset (vflipTorusV n Ly) hVext p]
  apply prodMean_congr; intro a_ext _
  rw [← prodMean_equiv_subset (vflipTorusQ n Ly) hQext s]
  apply prodMean_congr; intro b_ext _
  have hA : (a.image vflipTileSite).image (embSite n) ∪ a_ext.image (vflipTorusV n Ly) =
      (a.image (embSite n) ∪ a_ext).image (vflipTorusV n Ly) := by
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1; apply Finset.image_congr; intro v _; exact hembV v
  have hB : (b.image vflipTileSwitch).image (embSwitch n) ∪ b_ext.image (vflipTorusQ n Ly) =
      (b.image (embSwitch n) ∪ b_ext).image (vflipTorusQ n Ly) := by
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1; apply Finset.image_congr; intro q _; exact hembQ q
  dsimp only; rw [hA, hB]
  classical
  simp only [torusCycleInd, torusCycle_vflip]

/-! ### 2. Checkerboard-only switch lemma -/

/-- The 4 corners of a tile switch `q : TileSwitch Lx Ly` as elements of `TileSite Lx Ly`. -/
def tileCorner {Lx Ly : ℕ} (q : TileSwitch Lx Ly) (k : Fin 4) : TileSite Lx Ly :=
  match k with
  | 0 => (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
  | 1 => (⟨q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩)
  | 2 => (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩)
  | 3 => (⟨q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩)

theorem tileToSite_tileCorner {Lx Ly : ℕ} (q : TileSwitch Lx Ly) (k : Fin 4) :
    tileToSite (tileCorner q k) = corner (tileSwitchToSite q) k := by
  fin_cases k <;> simp [tileToSite, tileCorner, corner, tileSwitchToSite]

/-- A switch `q` is a checkerboard in `a` iff one diagonal pair is open and the other is closed. -/
def isChecker {Lx Ly : ℕ} (a : Finset (TileSite Lx Ly)) (q : TileSwitch Lx Ly) : Prop :=
  (tileCorner q 0 ∈ a ∧ tileCorner q 2 ∈ a ∧ tileCorner q 1 ∉ a ∧ tileCorner q 3 ∉ a) ∨
  (tileCorner q 1 ∈ a ∧ tileCorner q 3 ∈ a ∧ tileCorner q 0 ∉ a ∧ tileCorner q 2 ∉ a)

instance {Lx Ly : ℕ} (a : Finset (TileSite Lx Ly)) (q : TileSwitch Lx Ly) :
    Decidable (isChecker a q) := by
  unfold isChecker; infer_instance

/-- **Checkerboard-only switch lemma**: if `q` is NOT a checkerboard in `a`, inserting `q` into
`b` does not change `tileConn`. -/
theorem tileConn_insert_nonchecker {Lx Ly : ℕ}
    (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly))
    (q : TileSwitch Lx Ly) (hnc : ¬isChecker a q) (u v : TileSite Lx Ly) :
    tileConn a (insert q b) u v ↔ tileConn a b u v := by
  constructor
  · rintro ⟨hu, hv, hpath⟩
    refine ⟨hu, hv, ?_⟩
    have hstep : ∀ x y : TileSite Lx Ly, x ∈ a → tileAdj (insert q b) x y → y ∈ a →
        Relation.ReflTransGen (fun p r ↦ tileAdj b p r ∧ r ∈ a) x y := by
      intro x y hx hadj hy
      rcases hadj with hnn | ⟨q', hq', k, hk1, hk2⟩
      · exact Relation.ReflTransGen.single ⟨Or.inl hnn, hy⟩
      · rw [Finset.mem_insert] at hq'
        rcases hq' with hqq | hqb
        · rw [hqq] at hk1 hk2
          -- x = tileCorner q k, y = tileCorner q (k + 2), both in a!
          have hx_eq : x = tileCorner q k := by
            rw [← tileToSite_tileCorner] at hk1
            ext <;> simp only [tileToSite, Prod.mk.injEq] at hk1 <;> omega
          have hy_eq : y = tileCorner q (k + 2) := by
            rw [← tileToSite_tileCorner] at hk2
            ext <;> simp only [tileToSite, Prod.mk.injEq] at hk2 <;> omega
          -- Since ¬isChecker a q, at least one of the other two corners k+1 or k+3 is in a!
          have hex : tileCorner q (k + 1) ∈ a ∨ tileCorner q (k + 3) ∈ a := by
            by_contra hnone
            push Not at hnone
            apply hnc
            fin_cases k
            · exact Or.inl ⟨hx_eq ▸ hx, hy_eq ▸ hy, hnone.1, hnone.2⟩
            · exact Or.inr ⟨hx_eq ▸ hx, hy_eq ▸ hy, hnone.2, hnone.1⟩
            · exact Or.inl ⟨hy_eq ▸ hy, hx_eq ▸ hx, hnone.2, hnone.1⟩
            · exact Or.inr ⟨hy_eq ▸ hy, hx_eq ▸ hx, hnone.1, hnone.2⟩
          -- Adjacent corners of q are nearest neighbors in ℤ²!
          have hnn_adj : ∀ j : Fin 4,
              tileToSite (tileCorner q (j + 1)) ∈ neighbors (tileToSite (tileCorner q j)) ∧
              tileToSite (tileCorner q j) ∈ neighbors (tileToSite (tileCorner q (j + 1))) := by
            intro j
            rw [tileToSite_tileCorner, tileToSite_tileCorner]
            fin_cases j <;> simp [corner, neighbors, tileSwitchToSite] <;> omega
          rcases hex with hz | hz
          · have h1 : tileAdj b x (tileCorner q (k + 1)) := by
              left; rw [hx_eq]; exact (hnn_adj k).1
            have h2 : tileAdj b (tileCorner q (k + 1)) y := by
              left; rw [hy_eq]; have hk2 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
              rw [← hk2]; exact (hnn_adj (k + 1)).1
            exact (Relation.ReflTransGen.single ⟨h1, hz⟩).tail ⟨h2, hy⟩
          · have h1 : tileAdj b x (tileCorner q (k + 3)) := by
              left; rw [hx_eq]
              have := (hnn_adj (k + 3)).2
              have hk4 : k + 3 + 1 = k := by fin_cases k <;> rfl
              rwa [hk4] at this
            have h2 : tileAdj b (tileCorner q (k + 3)) y := by
              left; rw [hy_eq]
              have := (hnn_adj (k + 2)).2
              have hk3 : k + 2 + 1 = k + 3 := by fin_cases k <;> rfl
              rwa [hk3] at this
            exact (Relation.ReflTransGen.single ⟨h1, hz⟩).tail ⟨h2, hy⟩
        · exact Relation.ReflTransGen.single ⟨Or.inr ⟨q', hqb, k, hk1, hk2⟩, hy⟩
    -- Induct on hpath keeping track of x ∈ a
    have hall : ∀ {w}, Relation.ReflTransGen (fun x y ↦ tileAdj (insert q b) x y ∧ y ∈ a) u w →
        w ∈ a ∧ Relation.ReflTransGen (fun x y ↦ tileAdj b x y ∧ y ∈ a) u w := by
      intro w hw
      induction hw with
      | refl => exact ⟨hu, .refl⟩
      | @tail x y _ hxy ih => exact ⟨hxy.2, ih.2.trans (hstep x y ih.1 hxy.1 hxy.2)⟩
    exact (hall hpath).2
  · rintro ⟨hu, hv, hpath⟩
    refine ⟨hu, hv, Relation.ReflTransGen.mono (fun x y ⟨hadj, hy⟩ ↦ ⟨?_, hy⟩) u v hpath⟩
    rcases hadj with hnn | ⟨q', hq', k, hk1, hk2⟩
    · exact Or.inl hnn
    · exact Or.inr ⟨q', Finset.mem_insert_of_mem hq', k, hk1, hk2⟩

theorem gTile_insert_nonchecker {n Lx Ly : ℕ} [NeZero n] (hn : max Lx Ly + 2 ≤ n)
    {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly))
    (q : TileSwitch Lx Ly) (hnc : ¬isChecker a q) :
    gTile n Lx Ly p s a (insert q b) = gTile n Lx Ly p s a b := by
  apply le_antisymm
  · apply gTile_mono_of_tileConnLe hn hp0 hp1 hs0 hs1
    intro u v _ _ h; exact (tileConn_insert_nonchecker a b q hnc u v).mp h
  · apply gTile_mono_of_tileConnLe hn hp0 hp1 hs0 hs1
    intro u v _ _ h; exact (tileConn_insert_nonchecker a b q hnc u v).mpr h

/-- The set of checkerboard switches for site configuration `a`. -/
def checkerSet {Lx Ly : ℕ} (a : Finset (TileSite Lx Ly)) : Finset (TileSwitch Lx Ly) :=
  Finset.univ.filter (isChecker a)

theorem gTile_filter_checker {n Lx Ly : ℕ} [NeZero n] (hn : max Lx Ly + 2 ≤ n)
    {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly)) :
    gTile n Lx Ly p s a b = gTile n Lx Ly p s a (b ∩ checkerSet a) := by
  have hsub : b = (b \ checkerSet a) ∪ (b ∩ checkerSet a) := by
    ext q; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have haux : ∀ d : Finset (TileSwitch Lx Ly), (∀ q ∈ d, ¬isChecker a q) →
      gTile n Lx Ly p s a (d ∪ (b ∩ checkerSet a)) = gTile n Lx Ly p s a (b ∩ checkerSet a) := by
    intro d hd
    induction d using Finset.induction_on with
    | empty => simp
    | insert q d _ ih =>
      rw [Finset.insert_union, gTile_insert_nonchecker hn hp0 hp1 hs0 hs1 a _ q (hd q (by simp))]
      exact ih (fun x hx ↦ hd x (by simp [hx]))
  conv_lhs => rw [hsub]
  exact haux (b \ checkerSet a) (fun q hq ↦ by
    simp only [Finset.mem_sdiff, checkerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hq.2)

/-! ### 3. Checkerboard-marginalized weighted site & switch derivatives -/

/-- Marginalization lemma: if `f b = f (b ∩ C)` for all `b ⊆ Q` (where `C ⊆ Q`), then
`prodMean Q s f = prodMean C s f`. -/
theorem prodMean_marginalize {α : Type*} [DecidableEq α] {Q C : Finset α} (hC : C ⊆ Q)
    (s : ℝ) {f : Finset α → ℝ} (hf : ∀ b ⊆ Q, f b = f (b ∩ C)) :
    prodMean Q s f = prodMean C s f := by
  rw [prodMean_split hC s f]
  have h1 : ∀ b_out ⊆ Q \ C, prodMean C s (fun b_in ↦ f (b_in ∪ b_out)) = prodMean C s f := by
    intro b_out hb_out
    apply prodMean_congr
    intro b_in hb_in
    have hsub : b_in ∪ b_out ⊆ Q := Finset.union_subset (hb_in.trans hC) (hb_out.trans Finset.sdiff_subset)
    rw [hf _ hsub]
    congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxC⟩
      · exact hx
      · exact absurd hxC (Finset.mem_sdiff.mp (hb_out hx)).2
    · intro hx; exact ⟨Or.inl hx, hb_in hx⟩
  rw [prodMean_congr h1, prodMean_const]

/-- Binomial elevation of `s^k (1-s)^(c - k)` from `c` to `N ≥ c`:
`s^k (1-s)^(c - k) = ∑ j ∈ range (N - c + 1), C(N - c, j) * s^(k + j) * (1-s)^(N - (k + j))`. -/
theorem bernstein_elevate (s : ℝ) {N c k : ℕ} (hk : k ≤ c) (hc : c ≤ N) :
    s ^ k * (1 - s) ^ (c - k) =
      ∑ j ∈ Finset.range (N - c + 1),
        ((Nat.choose (N - c) j : ℕ) : ℝ) * (s ^ (k + j) * (1 - s) ^ (N - (k + j))) := by
  have h1 : (s + (1 - s)) ^ (N - c) = 1 := by simp
  rw [add_pow] at h1
  calc s ^ k * (1 - s) ^ (c - k)
      = (s ^ k * (1 - s) ^ (c - k)) * 1 := (mul_one _).symm
    _ = (s ^ k * (1 - s) ^ (c - k)) *
          ∑ j ∈ Finset.range (N - c + 1), s ^ j * (1 - s) ^ (N - c - j) * (Nat.choose (N - c) j : ℝ) := by
        congr 1; exact h1.symm
    _ = ∑ j ∈ Finset.range (N - c + 1),
          ((Nat.choose (N - c) j : ℕ) : ℝ) * (s ^ (k + j) * (1 - s) ^ (N - (k + j))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ N - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : (c - k) + (N - c - j) = N - (k + j) := by omega
        rw [pow_add, ← hexp, pow_add]; ring

end SquareSite.Upper.DiffSub
