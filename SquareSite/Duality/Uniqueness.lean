module

public import SquareSite.Duality.Hubs
public import SquareSite.Duality.ZeroOne
public import SquareSite.Duality.Harris
public import SquareSite.Duality.Exclusion
public import SquareSite.Duality.SubcriticalCrossing

/-! # Uniqueness of the infinite open cluster on `(Site, Adj)`

Proof by Burton–Keane (1989) in the finite cut-hub formulation (`Hubs.card_add_two_le_card_of_isHub`):
for any `0 < p < 1`, `marks`-almost surely there is at most one infinite `Adj`-open cluster. -/

@[expose] public section

open MeasureTheory Set SimpleGraph Finset
open scoped BigOperators ENNReal unitInterval

namespace SquareSite.Duality

theorem site_adj_symm {a b : Site} (h : Adj a b) : Adj b a := by
  rw [← mem_neighbors_iff_adj] at h ⊢
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  omega

theorem site_adj_ne {a b : Site} (h : Adj a b) : a ≠ b := by
  rw [← mem_neighbors_iff_adj] at h
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rintro ⟨rfl, rfl⟩
  omega

private theorem adj_step_bound {a b : Site} (h : Adj a b) :
    (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1 := by
  rw [← mem_neighbors_iff_adj] at h
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  omega

theorem adj_shift {a b t : Site} : Adj a b ↔ Adj (a + t) (b + t) := by
  simp only [← mem_neighbors_iff_adj]
  have h := neighbors_shift (a := a + t) (b := b + t) (t := t)
  have e1 : a + t - t = a := add_sub_cancel_right a t
  have e2 : b + t - t = b := add_sub_cancel_right b t
  rw [e1, e2] at h
  exact h.symm

/-- Nearest-neighbour simple graph on `Site`. -/
def siteGraph : SimpleGraph Site where
  Adj := SquareSite.Adj
  symm := ⟨fun _ _ h ↦ site_adj_symm h⟩
  loopless := ⟨fun _ h ↦ site_adj_ne h rfl⟩

/-- Subgraph of open sites in `o : Site → Bool`. -/
def openGraph (o : Site → Bool) : SimpleGraph Site :=
  withinGraph siteGraph {z | o z = true}

@[simp] theorem openGraph_adj {o : Site → Bool} {u v : Site} :
    (openGraph o).Adj u v ↔ Adj u v ∧ o u = true ∧ o v = true := by
  simp [openGraph, withinGraph_adj, siteGraph]

theorem reachable_iff_exists_isWalk (G : SimpleGraph Site) (x y : Site) :
    G.Reachable x y ↔ ∃ l : List Site, IsWalk G.Adj x l ∧ lastOf x l = y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨[], trivial, rfl⟩
    | @cons a b c h _ ih =>
      obtain ⟨l, hl, hlast⟩ := ih
      exact ⟨b :: l, ⟨h, hl⟩, hlast⟩
  · rintro ⟨l, hl, rfl⟩
    induction l generalizing x with
    | nil => exact SimpleGraph.Reachable.refl x
    | cons b rest ih => exact (SimpleGraph.Adj.reachable hl.1).trans (ih b hl.2)

theorem walk_append {R : Site → Site → Prop} {a : Site} {l₁ l₂ : List Site}
    (h1 : IsWalk R a l₁) (h2 : IsWalk R (lastOf a l₁) l₂) :
    IsWalk R a (l₁ ++ l₂) ∧ lastOf a (l₁ ++ l₂) = lastOf (lastOf a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => exact ⟨h2, rfl⟩
  | cons b rest ih =>
    obtain ⟨hab, hrest⟩ := h1
    obtain ⟨hw, hl⟩ := ih hrest h2
    exact ⟨⟨hab, hw⟩, hl⟩

/-- Infinite open component at `x` for `o`. -/
def infCluster (o : Site → Bool) (x : Site) : Prop :=
  Set.Infinite {y | (openGraph o).Reachable x y}

/-- There exist `k` pairwise disconnected infinite open components in `o`. -/
def atLeastKInf (k : ℕ) (o : Site → Bool) : Prop :=
  ∃ f : Fin k → Site, (∀ i, infCluster o (f i)) ∧ ∀ i j, i ≠ j → ¬ (openGraph o).Reachable (f i) (f j)

/-- Almost sure uniqueness predicate: at most one infinite open cluster. -/
def atMostOneInf (o : Site → Bool) : Prop := ¬ atLeastKInf 2 o

/-- Square box `[-r, r]²`. -/
def box (r : ℕ) : Finset Site :=
  Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r

theorem mem_box {r : ℕ} {z : Site} :
    z ∈ box r ↔ (-(r : ℤ) ≤ z.1 ∧ z.1 ≤ r ∧ -(r : ℤ) ≤ z.2 ∧ z.2 ≤ r) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  tauto

theorem box_mono {r s : ℕ} (h : r ≤ s) : box r ⊆ box s := by
  intro z hz
  rw [mem_box] at hz ⊢
  omega

theorem zero_mem_box (r : ℕ) : (0, 0) ∈ box r := by
  rw [mem_box]; omega

theorem box_sdiff_card (M : ℕ) (hM : 1 ≤ M) : (box M \ box (M - 1)).card ≤ 8 * M := by
  have hsub : box (M - 1) ⊆ box M := box_mono (by omega)
  rw [Finset.card_sdiff_of_subset hsub]
  have hcard : ∀ k : ℕ, (box k).card = (2 * k + 1) ^ 2 := by
    intro k
    simp only [box, Finset.card_product, Int.card_Icc]
    have e : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
    rw [e]; ring
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.sub_add_cancel hM).symm⟩
  rw [Nat.add_sub_cancel, hcard (m + 1), hcard m]
  have h8 : (2 * (m + 1) + 1) ^ 2 = (2 * m + 1) ^ 2 + 8 * (m + 1) := by ring
  omega

theorem box_connected (r : ℕ) :
    ∀ x ∈ box r, ∀ y ∈ box r, (withinGraph siteGraph ↑(box r)).Reachable x y := by
  have reach_zero : ∀ z ∈ box r, (withinGraph siteGraph ↑(box r)).Reachable z (0, 0) := by
    intro ⟨zx, zy⟩ hz
    have stepY : ∀ n : ℕ, ∀ y : ℤ, y.natAbs = n → -(r : ℤ) ≤ zx → zx ≤ r →
        -(r : ℤ) ≤ y → y ≤ r →
        (withinGraph siteGraph ↑(box r)).Reachable (zx, y) (zx, 0) := by
      intro n
      induction n with
      | zero =>
        intro y hy _ _ _ _
        have : y = 0 := Int.natAbs_eq_zero.mp hy
        subst this; rfl
      | succ k ih =>
        intro y hy hx1 hx2 hy1 hy2
        by_cases hpos : 0 < y
        · have hadj : (withinGraph siteGraph ↑(box r)).Adj (zx, y) (zx, y - 1) := by
            refine ⟨?_, mem_box.mpr ⟨hx1, hx2, hy1, hy2⟩, mem_box.mpr ⟨hx1, hx2, by omega, by omega⟩⟩
            dsimp only [siteGraph]; rw [← mem_neighbors_iff_adj]; simp [neighbors]
          exact hadj.reachable.trans (ih (y - 1) (by omega) hx1 hx2 (by omega) (by omega))
        · have hneg : y < 0 := by omega
          have hadj : (withinGraph siteGraph ↑(box r)).Adj (zx, y) (zx, y + 1) := by
            refine ⟨?_, mem_box.mpr ⟨hx1, hx2, hy1, hy2⟩, mem_box.mpr ⟨hx1, hx2, by omega, by omega⟩⟩
            dsimp only [siteGraph]; rw [← mem_neighbors_iff_adj]; simp [neighbors]
          exact hadj.reachable.trans (ih (y + 1) (by omega) hx1 hx2 (by omega) (by omega))
    have stepX : ∀ n : ℕ, ∀ x : ℤ, x.natAbs = n → -(r : ℤ) ≤ x → x ≤ r →
        (withinGraph siteGraph ↑(box r)).Reachable (x, 0) (0, 0) := by
      intro n
      induction n with
      | zero =>
        intro x hx _ _
        have : x = 0 := Int.natAbs_eq_zero.mp hx
        subst this; rfl
      | succ k ih =>
        intro x hx hx1 hx2
        by_cases hpos : 0 < x
        · have hadj : (withinGraph siteGraph ↑(box r)).Adj (x, 0) (x - 1, 0) := by
            refine ⟨?_, mem_box.mpr ⟨hx1, hx2, by omega, by omega⟩,
              mem_box.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
            dsimp only [siteGraph]; rw [← mem_neighbors_iff_adj]; simp [neighbors]
          exact hadj.reachable.trans (ih (x - 1) (by omega) (by omega) (by omega))
        · have hneg : x < 0 := by omega
          have hadj : (withinGraph siteGraph ↑(box r)).Adj (x, 0) (x + 1, 0) := by
            refine ⟨?_, mem_box.mpr ⟨hx1, hx2, by omega, by omega⟩,
              mem_box.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
            dsimp only [siteGraph]; rw [← mem_neighbors_iff_adj]; simp [neighbors]
          exact hadj.reachable.trans (ih (x + 1) (by omega) (by omega) (by omega))
    rw [mem_box] at hz
    exact (stepY zy.natAbs zy rfl hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).trans
      (stepX zx.natAbs zx rfl hz.1 hz.2.1)
  intro x hx y hy
  exact (reach_zero x hx).trans (reach_zero y hy).symm

/-- Translated box `c + [-r, r]²`. -/
def boxAt (c : Site) (r : ℕ) : Finset Site :=
  (box r).image (· + c)

theorem mem_boxAt {c : Site} {r : ℕ} {z : Site} :
    z ∈ boxAt c r ↔ z - c ∈ box r := by
  simp only [boxAt, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; simpa using hw
  · intro h; exact ⟨z - c, h, sub_add_cancel z c⟩

private theorem infinite_reachable_iff (G : SimpleGraph Site) (x : Site) :
    Set.Infinite {y | G.Reachable x y} ↔ ∀ M : ℕ, ∃ y, M ≤ y.1.natAbs + y.2.natAbs ∧ G.Reachable x y := by
  constructor
  · intro hinf M
    by_contra h
    push Not at h
    have hsub : {y | G.Reachable x y} ⊆ (box M : Set Site) := by
      intro y hy
      by_contra hmem
      rw [Finset.mem_coe, mem_box] at hmem
      have hle : M ≤ y.1.natAbs + y.2.natAbs := by omega
      exact h y hle hy
    exact hinf ((box M).finite_toSet.subset hsub)
  · intro hunb hfin
    let K := hfin.toFinset.sup (fun y : Site ↦ y.1.natAbs + y.2.natAbs)
    obtain ⟨y, hyK, hyr⟩ := hunb (K + 1)
    have hy : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr hyr
    have hle : y.1.natAbs + y.2.natAbs ≤ K :=
      Finset.le_sup (f := fun y : Site ↦ y.1.natAbs + y.2.natAbs) hy
    omega

private theorem infCluster_iff_unbounded (o : Site → Bool) (x : Site) :
    infCluster o x ↔ ∀ R : ℕ, ∃ y : Site, R ≤ y.1.natAbs + y.2.natAbs ∧ (openGraph o).Reachable x y :=
  infinite_reachable_iff (openGraph o) x

private theorem isWalk_withinGraph_dependsOnly (R : Set Site) (x : Site) (l : List Site) :
    DependsOnly (x :: l).toFinset fun o ↦ IsWalk (withinGraph (openGraph o) R).Adj x l := by
  induction l generalizing x with
  | nil => intro o o' _ _; trivial
  | cons b rest ih =>
    intro o o' heq ⟨hstep, hrest⟩
    have hx : x ∈ (x :: b :: rest).toFinset := by simp
    have hb : b ∈ (x :: b :: rest).toFinset := by simp
    refine ⟨?_, ih b o o' (fun z hz ↦ heq z (by simp only [List.mem_toFinset, List.mem_cons] at hz ⊢; exact Or.inr hz)) hrest⟩
    simp only [withinGraph_adj, openGraph_adj] at hstep ⊢
    rw [← heq x hx, ← heq b hb]
    exact hstep

private theorem isWalk_withinGraph_measurable (R : Set Site) (x : Site) (l : List Site)
    (p : unitInterval) :
    MeasurableSet {u : Ranks | IsWalk (withinGraph (openGraph (occupiedAt p u)) R).Adj x l} :=
  cyl_measurable (isWalk_withinGraph_dependsOnly R x l) p

theorem infClusterIn_measurable (R : Set Site) (x : Site) (p : unitInterval) :
    MeasurableSet {u : Ranks | Set.Infinite {y | (withinGraph (openGraph (occupiedAt p u)) R).Reachable x y}} := by
  have heq : {u : Ranks | Set.Infinite {y | (withinGraph (openGraph (occupiedAt p u)) R).Reachable x y}} =
      ⋂ M : ℕ, ⋃ y : Site, ⋃ l : List Site,
        if M ≤ y.1.natAbs + y.2.natAbs ∧ lastOf x l = y then
          {u : Ranks | IsWalk (withinGraph (openGraph (occupiedAt p u)) R).Adj x l}
        else ∅ := by
    ext u
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, infinite_reachable_iff]
    refine forall_congr' fun M ↦ ?_
    constructor
    · rintro ⟨y, hyM, hyr⟩
      obtain ⟨l, hl, hlast⟩ := (reachable_iff_exists_isWalk _ x y).mp hyr
      refine ⟨y, l, ?_⟩
      simp [hyM, hlast, hl]
    · rintro ⟨y, l, hyl⟩
      split_ifs at hyl with hc
      · exact ⟨y, hc.1, (reachable_iff_exists_isWalk _ x y).mpr ⟨l, hyl, hc.2⟩⟩
      · exact False.elim hyl
  rw [heq]
  refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun l ↦ ?_
  split_ifs
  · exact isWalk_withinGraph_measurable R x l p
  · exact MeasurableSet.empty

theorem infCluster_measurable (x : Site) (p : unitInterval) :
    MeasurableSet {u : Ranks | infCluster (occupiedAt p u) x} := by
  have h : {u : Ranks | infCluster (occupiedAt p u) x} =
      {u : Ranks | Set.Infinite {y | (withinGraph (openGraph (occupiedAt p u)) Set.univ).Reachable x y}} := by
    ext u
    simp only [Set.mem_ofPred_eq, infCluster]
    have e : withinGraph (openGraph (occupiedAt p u)) Set.univ = openGraph (occupiedAt p u) := by
      ext a b; simp
    rw [e]
  rw [h]
  exact infClusterIn_measurable Set.univ x p

private theorem not_reachable_withinGraph_measurable (R : Set Site) (x y : Site) (p : unitInterval) :
    MeasurableSet {u : Ranks | ¬ (withinGraph (openGraph (occupiedAt p u)) R).Reachable x y} := by
  have heq : {u : Ranks | ¬ (withinGraph (openGraph (occupiedAt p u)) R).Reachable x y} =
      ⋂ l : List Site,
        if lastOf x l = y then
          {u : Ranks | IsWalk (withinGraph (openGraph (occupiedAt p u)) R).Adj x l}ᶜ
        else Set.univ := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, reachable_iff_exists_isWalk]
    constructor
    · intro hn l
      split_ifs with hl
      · exact fun hw ↦ hn ⟨l, hw, hl⟩
      · exact Set.mem_univ u
    · rintro h ⟨l, hw, rfl⟩
      have := h l
      simp only [↓reduceIte] at this
      exact this hw
  rw [heq]
  refine MeasurableSet.iInter fun l ↦ ?_
  split_ifs
  · exact (isWalk_withinGraph_measurable R x l p).compl
  · exact MeasurableSet.univ

private theorem not_reachable_measurable (x y : Site) (p : unitInterval) :
    MeasurableSet {u : Ranks | ¬ (openGraph (occupiedAt p u)).Reachable x y} := by
  have e : ∀ o, withinGraph (openGraph o) Set.univ = openGraph o := fun o ↦ by ext a b; simp
  simpa only [e] using not_reachable_withinGraph_measurable Set.univ x y p

theorem atLeastKInf_measurable (k : ℕ) (p : unitInterval) :
    MeasurableSet {u : Ranks | atLeastKInf k (occupiedAt p u)} := by
  have heq : {u : Ranks | atLeastKInf k (occupiedAt p u)} =
      ⋃ f : Fin k → Site,
        (⋂ i : Fin k, {u : Ranks | infCluster (occupiedAt p u) (f i)}) ∩
        (⋂ i : Fin k, ⋂ j : Fin k,
          if i ≠ j then {u : Ranks | ¬ (openGraph (occupiedAt p u)).Reachable (f i) (f j)}
          else Set.univ) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, atLeastKInf]
    refine exists_congr fun f ↦ and_congr Iff.rfl ?_
    constructor
    · intro h i j; split_ifs with hij <;> [exact h i j hij; exact Set.mem_univ u]
    · intro h i j hij; have := h i j; simp [hij] at this; exact this
  rw [heq]
  refine MeasurableSet.iUnion fun f ↦ (MeasurableSet.iInter fun i ↦ infCluster_measurable (f i) p).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  split_ifs
  · exact not_reachable_measurable (f i) (f j) p
  · exact MeasurableSet.univ

/-- Graph isomorphism under lattice translation. -/
private theorem reachable_withinGraph_shift {o : Site → Bool} {R : Set Site} {t x y : Site} :
    (withinGraph (openGraph fun z ↦ o (z + t)) R).Reachable x y ↔
      (withinGraph (openGraph o) ((fun z ↦ z - t) ⁻¹' R)).Reachable (x + t) (y + t) := by
  simp only [reachable_iff_exists_isWalk]
  have fwd : ∀ (a : Site) (l : List Site),
      IsWalk (withinGraph (openGraph fun z ↦ o (z + t)) R).Adj a l →
      IsWalk (withinGraph (openGraph o) ((fun z ↦ z - t) ⁻¹' R)).Adj (a + t) (l.map (· + t)) ∧
        lastOf (a + t) (l.map (· + t)) = lastOf a l + t := by
    intro a l
    induction l generalizing a with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons b rest ih =>
      rintro ⟨hab, hrest⟩
      simp only [withinGraph_adj, openGraph_adj] at hab
      obtain ⟨hw, hl⟩ := ih b hrest
      refine ⟨⟨?_, hw⟩, hl⟩
      simp only [withinGraph_adj, openGraph_adj, Set.mem_preimage, add_sub_cancel_right]
      exact ⟨⟨adj_shift.mp hab.1.1, hab.1.2⟩, hab.2⟩
  have bwd : ∀ (a : Site) (l : List Site),
      IsWalk (withinGraph (openGraph o) ((fun z ↦ z - t) ⁻¹' R)).Adj a l →
      IsWalk (withinGraph (openGraph fun z ↦ o (z + t)) R).Adj (a - t) (l.map (· - t)) ∧
        lastOf (a - t) (l.map (· - t)) = lastOf a l - t := by
    intro a l
    induction l generalizing a with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons b rest ih =>
      rintro ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, hrest⟩
      simp only [Set.mem_preimage] at h4 h5
      obtain ⟨hw, hl⟩ := ih b hrest
      refine ⟨⟨?_, hw⟩, hl⟩
      simp only [withinGraph_adj, openGraph_adj, sub_add_cancel]
      exact ⟨⟨adj_shift.mpr (by rw [sub_add_cancel, sub_add_cancel]; exact h1), h2, h3⟩, h4, h5⟩
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hw, hlast⟩ := fwd x l hl
    exact ⟨l.map (· + t), hw, hlast⟩
  · rintro ⟨l, hl, hlast⟩
    obtain ⟨hw, hl2⟩ := bwd (x + t) l hl
    refine ⟨l.map (· - t), by simpa [add_sub_cancel_right] using hw, ?_⟩
    simpa [add_sub_cancel_right, hlast] using hl2

theorem atLeastKInf_shift_inv (k : ℕ) (t : Site) (p : unitInterval) :
    shiftMarks t ⁻¹' {u : Ranks | atLeastKInf k (occupiedAt p u)} =
      {u : Ranks | atLeastKInf k (occupiedAt p u)} := by
  have reach_shift : ∀ (o : Site → Bool) (x y : Site),
      (openGraph fun z ↦ o (z + t)).Reachable x y ↔ (openGraph o).Reachable (x + t) (y + t) := by
    intro o x y
    have h := reachable_withinGraph_shift (o := o) (R := Set.univ) (t := t) (x := x) (y := y)
    have e1 : withinGraph (openGraph fun z ↦ o (z + t)) Set.univ = openGraph fun z ↦ o (z + t) := by
      ext a b; simp
    have e2 : ((fun z ↦ z - t) ⁻¹' Set.univ : Set Site) = Set.univ := rfl
    have e3 : withinGraph (openGraph o) Set.univ = openGraph o := by ext a b; simp
    rwa [e1, e2, e3] at h
  have inf_shift : ∀ (o : Site → Bool) (x : Site),
      infCluster (fun z ↦ o (z + t)) x ↔ infCluster o (x + t) := by
    intro o x
    have himg : {y | (openGraph o).Reachable (x + t) y} =
        (· + t) '' {y | (openGraph fun z ↦ o (z + t)).Reachable x y} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro hy
        exact ⟨y - t, (reach_shift o x (y - t)).mpr (by simpa [sub_add_cancel] using hy),
          sub_add_cancel y t⟩
      · rintro ⟨z, hz, rfl⟩
        exact (reach_shift o x z).mp hz
    simp only [infCluster, himg]
    exact (Set.infinite_image_iff (add_left_injective t).injOn).symm
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, atLeastKInf]
  have eocc : occupiedAt p (shiftMarks t u) = fun z ↦ occupiedAt p u (z + t) := rfl
  rw [eocc]
  constructor
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨fun i ↦ f i + t, fun i ↦ (inf_shift _ (f i)).mp (hf i), fun i j hij h ↦ ?_⟩
    exact hdisj i j hij ((reach_shift _ (f i) (f j)).mpr h)
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨fun i ↦ f i - t, fun i ↦ (inf_shift _ (f i - t)).mpr ?_, fun i j hij h ↦ ?_⟩
    · simpa [sub_add_cancel] using hf i
    · exact hdisj i j hij (by simpa [sub_add_cancel] using (reach_shift _ (f i - t) (f j - t)).mp h)

theorem atLeastKInf_zero_one (k : ℕ) (p : unitInterval) :
    marks.real {u : Ranks | atLeastKInf k (occupiedAt p u)} = 0 ∨
      marks.real {u : Ranks | atLeastKInf k (occupiedAt p u)} = 1 :=
  marks_zero_one_of_shift (1, 0) (by simp) (atLeastKInf_measurable k p) (atLeastKInf_shift_inv k (1, 0) p)

/-- Force all sites in `F` to rank `0` (hence open for every `p : unitInterval`). -/
def forceOpen (F : Finset Site) (u : Ranks) : Ranks := fun z ↦ if z ∈ F then 0 else u z

def openOn (F : Finset Site) (o : Site → Bool) : Site → Bool := fun z ↦ decide (z ∈ F) || o z

theorem forceOpen_measurable (F : Finset Site) : Measurable (forceOpen F) :=
  Measurable.of_eval fun z ↦ by
    by_cases h : z ∈ F
    · simp only [forceOpen, h, ↓reduceIte]; exact measurable_const
    · simp only [forceOpen, h, ↓reduceIte]; exact measurable_pi_apply z

theorem occupiedAt_forceOpen (p : unitInterval) (F : Finset Site) (u : Ranks) :
    occupiedAt p (forceOpen F u) = openOn F (occupiedAt p u) := by
  funext z
  by_cases h : z ∈ F
  · simp [occupiedAt, forceOpen, openOn, h]
  · simp [occupiedAt, forceOpen, openOn, h]

theorem insertion_tolerance (F : Finset Site) (p : unitInterval) {P : (Site → Bool) → Prop}
    (hm : MeasurableSet {u : Ranks | P (occupiedAt p u)}) :
    (p : ℝ) ^ F.card * marks.real {u : Ranks | P (openOn F (occupiedAt p u))} ≤
      marks.real {u : Ranks | P (occupiedAt p u)} := by
  let E₁ : Set Ranks := {u : Ranks | P (openOn F (occupiedAt p u))}
  let E₂ : Set Ranks := pattern p F F
  have hE₁_eq : E₁ = forceOpen F ⁻¹' {u : Ranks | P (occupiedAt p u)} := by
    ext u; simp [E₁, occupiedAt_forceOpen]
  have h₁ : MeasurableSet E₁ := hE₁_eq ▸ hm.preimage (forceOpen_measurable F)
  have h₂ : MeasurableSet E₂ := pattern_measurable p F F
  have d₁ : ∀ u v : Ranks, (∀ z ∈ (F : Set Site)ᶜ, u z = v z) → u ∈ E₁ → v ∈ E₁ := by
    intro u v heq hu
    have e : forceOpen F u = forceOpen F v := by
      funext z
      by_cases h : z ∈ F
      · simp [forceOpen, h]
      · simp [forceOpen, h, heq z h]
    dsimp only [E₁] at hu ⊢
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [← occupiedAt_forceOpen, ← e, occupiedAt_forceOpen]
    exact hu
  have d₂ : ∀ u v : Ranks, (∀ z ∈ (F : Set Site)ᶜᶜ, u z = v z) → u ∈ E₂ → v ∈ E₂ := by
    intro u v heq hu
    rw [compl_compl] at heq
    rw [pattern_mem] at hu ⊢
    intro z hz
    have heqz : occupiedAt p v z = occupiedAt p u z := by simp [occupiedAt, heq z hz]
    rw [heqz]
    exact hu z hz
  have hind := indep_split (F : Set Site)ᶜ h₁ h₂ d₁ d₂
  have hsub : E₁ ∩ E₂ ⊆ {u : Ranks | P (occupiedAt p u)} := by
    rintro u ⟨h1, h2⟩
    rw [pattern_mem] at h2
    have heq : openOn F (occupiedAt p u) = occupiedAt p u := by
      funext z
      by_cases h : z ∈ F
      · have hz := h2 z h
        simp [openOn, h, hz]
      · simp [openOn, h]
    simpa [E₁, heq] using h1
  have hle : marks.real (E₁ ∩ E₂) ≤ marks.real {u : Ranks | P (occupiedAt p u)} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hmass : marks.real E₂ = (p : ℝ) ^ F.card := by
    have := pattern_mass p (s := F) (a := F) Finset.Subset.rfl
    simpa [E₂] using this
  rw [hind, hmass] at hle
  linarith

/-- Event that `k` pairwise disconnected infinite open components intersect `box r`. -/
def meetsBoxK (k r : ℕ) (o : Site → Bool) : Prop :=
  ∃ f : Fin k → Site, (∀ i, f i ∈ box r) ∧ (∀ i, infCluster o (f i)) ∧
    ∀ i j, i ≠ j → ¬ (openGraph o).Reachable (f i) (f j)

theorem meetsBoxK_measurable (k r : ℕ) (p : unitInterval) :
    MeasurableSet {u : Ranks | meetsBoxK k r (occupiedAt p u)} := by
  have heq : {u : Ranks | meetsBoxK k r (occupiedAt p u)} =
      ⋃ f : Fin k → Site,
        if ∀ i, f i ∈ box r then
          (⋂ i : Fin k, {u : Ranks | infCluster (occupiedAt p u) (f i)}) ∩
          (⋂ i : Fin k, ⋂ j : Fin k,
            if i ≠ j then {u : Ranks | ¬ (openGraph (occupiedAt p u)).Reachable (f i) (f j)}
            else Set.univ)
        else ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, meetsBoxK]
    refine exists_congr fun f ↦ ?_
    split_ifs with hf
    · simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨_, h2, h3⟩
        refine ⟨h2, fun i j ↦ ?_⟩
        split_ifs with hij
        · exact h3 i j hij
        · exact Set.mem_univ u
      · rintro ⟨h2, h3⟩
        refine ⟨hf, h2, fun i j hij ↦ ?_⟩
        have := h3 i j
        simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte] at this
        exact this
    · simp only [Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h, _⟩ ↦ hf h
  rw [heq]
  refine MeasurableSet.iUnion fun f ↦ ?_
  split_ifs
  · refine (MeasurableSet.iInter fun i ↦ infCluster_measurable (f i) p).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
    split_ifs
    · exact not_reachable_measurable (f i) (f j) p
    · exact MeasurableSet.univ
  · exact MeasurableSet.empty

private theorem atLeastKInf_subset_iUnion_meetsBoxK (k : ℕ) (p : unitInterval) :
    {u : Ranks | atLeastKInf k (occupiedAt p u)} ⊆
      ⋃ r : ℕ, {u : Ranks | meetsBoxK k r (occupiedAt p u)} := by
  rintro u ⟨f, hf, hdisj⟩
  classical
  let r : ℕ := Finset.univ.sup fun i : Fin k ↦ max (f i).1.natAbs (f i).2.natAbs
  refine Set.mem_iUnion.mpr ⟨r, f, fun i ↦ ?_, hf, hdisj⟩
  rw [mem_box]
  have hi : max (f i).1.natAbs (f i).2.natAbs ≤ r :=
    Finset.le_sup (f := fun j : Fin k ↦ max (f j).1.natAbs (f j).2.natAbs) (Finset.mem_univ i)
  omega

private theorem exists_meetsBoxK_pos (k : ℕ) (p : unitInterval)
    (h1 : marks.real {u : Ranks | atLeastKInf k (occupiedAt p u)} = 1) :
    ∃ r : ℕ, 0 < marks.real {u : Ranks | meetsBoxK k r (occupiedAt p u)} := by
  by_contra h
  push Not at h
  have hzero : ∀ r : ℕ, marks {u : Ranks | meetsBoxK k r (occupiedAt p u)} = 0 := by
    intro r
    have hle : marks.real {u : Ranks | meetsBoxK k r (occupiedAt p u)} ≤ 0 := h r
    have hge : 0 ≤ marks.real {u : Ranks | meetsBoxK k r (occupiedAt p u)} := measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hle hge)
  have hunion : marks (⋃ r : ℕ, {u : Ranks | meetsBoxK k r (occupiedAt p u)}) = 0 :=
    measure_iUnion_null hzero
  have hsub : marks {u : Ranks | atLeastKInf k (occupiedAt p u)} = 0 :=
    measure_mono_null (atLeastKInf_subset_iUnion_meetsBoxK k p) hunion
  have : marks.real {u : Ranks | atLeastKInf k (occupiedAt p u)} = 0 := by
    simp [Measure.real, hsub]
  linarith

private theorem box_reachable_openOn {o : Site → Bool} {r : ℕ} {x y : Site}
    (hx : x ∈ box r) (hy : y ∈ box r) :
    (openGraph (openOn (box r) o)).Reachable x y := by
  refine (box_connected r x hx y hy).mono ?_
  intro a b hab
  simp only [withinGraph_adj, Finset.mem_coe, siteGraph] at hab
  simp only [openGraph_adj, openOn, hab.1, hab.2.1, hab.2.2, decide_true, Bool.true_or, and_self]

private theorem infCluster_openOn_case1 {o : Site → Bool} {r : ℕ}
    (hm : meetsBoxK 2 r o) (hno3 : ¬ atLeastKInf 3 o) :
    ¬ atLeastKInf 2 (openOn (box r) o) := by
  rintro ⟨g, hg, hdisj⟩
  let o' := openOn (box r) o
  have one_avoids : ∃ j : Fin 2, ∀ z ∈ box r, ¬ (openGraph o').Reachable (g j) z := by
    by_contra h
    push Not at h
    obtain ⟨c₀, hc₀, hr₀⟩ := h 0
    obtain ⟨c₁, hc₁, hr₁⟩ := h 1
    exact hdisj 0 1 (by decide) (hr₀.trans ((box_reachable_openOn hc₀ hc₁).trans hr₁.symm))
  obtain ⟨j, hj⟩ := one_avoids
  have avoids_o : ∀ y : Site, (openGraph o').Reachable (g j) y → (openGraph o).Reachable (g j) y := by
    intro y hy
    obtain ⟨l, hw, rfl⟩ := (reachable_iff_exists_isWalk _ _ _).mp hy
    refine (reachable_iff_exists_isWalk _ _ _).mpr ⟨l, ?_, rfl⟩
    clear hy
    have hnot : ∀ a : Site, (openGraph o').Reachable (g j) a → a ∉ box r :=
      fun a ha ham ↦ hj a ham ha
    have aux : ∀ (a : Site) (l : List Site), (openGraph o').Reachable (g j) a →
        IsWalk (openGraph o').Adj a l → IsWalk (openGraph o).Adj a l := by
      intro a l ha hw
      induction l generalizing a with
      | nil => trivial
      | cons b rest ih =>
        obtain ⟨hab, hrest⟩ := hw
        have ha_out : a ∉ box r := hnot a ha
        have hb_reach : (openGraph o').Reachable (g j) b := ha.trans (SimpleGraph.Adj.reachable hab)
        have hb_out : b ∉ box r := hnot b hb_reach
        simp only [openGraph_adj, o', openOn, ha_out, hb_out] at hab
        exact ⟨hab, ih b hb_reach hrest⟩
    exact aux (g j) l (SimpleGraph.Reachable.refl _) hw
  have hinf_o : infCluster o (g j) := by
    refine (hg j).mono ?_
    intro y hy
    exact avoids_o y hy
  have hdisj_o : ∀ z ∈ box r, ¬ (openGraph o).Reachable (g j) z := by
    intro z hz hrz
    have hrz' : (openGraph o').Reachable (g j) z := by
      refine hrz.mono ?_
      intro a b hab
      simp only [openGraph_adj, o', openOn] at hab ⊢
      exact ⟨hab.1, by simp [hab.2.1], by simp [hab.2.2]⟩
    exact hj z hz hrz'
  obtain ⟨f, hfbox, hfinf, hfdisj⟩ := hm
  let f3 : Fin 3 → Site := ![f 0, f 1, g j]
  apply hno3
  refine ⟨f3, fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · fin_cases i
    · exact hfinf 0
    · exact hfinf 1
    · exact hinf_o
  · fin_cases a <;> fin_cases b
    all_goals try contradiction
    · exact hfdisj 0 1 (by decide)
    · exact fun h ↦ hdisj_o (f 0) (hfbox 0) h.symm
    · exact hfdisj 1 0 (by decide)
    · exact fun h ↦ hdisj_o (f 1) (hfbox 1) h.symm
    · exact fun h ↦ hdisj_o (f 0) (hfbox 0) h
    · exact fun h ↦ hdisj_o (f 1) (hfbox 1) h

private theorem case1_atLeast2_contradiction (p : unitInterval) (hp : 0 < (p : ℝ))
    (h2 : marks.real {u : Ranks | atLeastKInf 2 (occupiedAt p u)} = 1)
    (h3 : marks.real {u : Ranks | atLeastKInf 3 (occupiedAt p u)} = 0) : False := by
  obtain ⟨r, hr⟩ := exists_meetsBoxK_pos 2 p h2
  let E_good : Set Ranks := {u : Ranks | meetsBoxK 2 r (occupiedAt p u) ∧ ¬ atLeastKInf 3 (occupiedAt p u)}
  have hm3 : marks {u : Ranks | atLeastKInf 3 (occupiedAt p u)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h3
  have hm_good : marks.real E_good = marks.real {u : Ranks | meetsBoxK 2 r (occupiedAt p u)} := by
    have hsub1 : E_good ⊆ {u : Ranks | meetsBoxK 2 r (occupiedAt p u)} := fun _ h ↦ h.1
    have hsub2 : {u : Ranks | meetsBoxK 2 r (occupiedAt p u)} ⊆
        E_good ∪ {u : Ranks | atLeastKInf 3 (occupiedAt p u)} := by
      intro u hu
      by_cases h3u : atLeastKInf 3 (occupiedAt p u)
      · exact Or.inr h3u
      · exact Or.inl ⟨hu, h3u⟩
    have hle1 : marks.real E_good ≤ marks.real {u : Ranks | meetsBoxK 2 r (occupiedAt p u)} :=
      measureReal_mono hsub1 (measure_ne_top _ _)
    have hle2 : marks.real {u : Ranks | meetsBoxK 2 r (occupiedAt p u)} ≤
        marks.real E_good + marks.real {u : Ranks | atLeastKInf 3 (occupiedAt p u)} :=
      (measureReal_mono hsub2 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith
  have hgood_pos : 0 < marks.real E_good := hm_good ▸ hr
  have hsub_tol : E_good ⊆ {u : Ranks | atMostOneInf (openOn (box r) (occupiedAt p u))} := by
    rintro u ⟨hm, hno3⟩
    exact infCluster_openOn_case1 hm hno3
  have htol_pos : 0 < marks.real {u : Ranks | atMostOneInf (openOn (box r) (occupiedAt p u))} :=
    hgood_pos.trans_le (measureReal_mono hsub_tol (measure_ne_top _ _))
  have htol := insertion_tolerance (box r) p (P := atMostOneInf) (atLeastKInf_measurable 2 p).compl
  have hp_pow : 0 < (p : ℝ) ^ (box r).card := pow_pos hp _
  have h1 : 0 < marks.real {u : Ranks | atMostOneInf (occupiedAt p u)} :=
    (mul_pos hp_pow htol_pos).trans_le htol
  have hc : {u : Ranks | atMostOneInf (occupiedAt p u)} = {u : Ranks | atLeastKInf 2 (occupiedAt p u)}ᶜ := rfl
  rw [hc, measureReal_compl (atLeastKInf_measurable 2 p), probReal_univ] at h1
  linarith

/-- Exterior boundary exit for an infinite open cluster intersecting `box r`. -/
private theorem exit_box_branch {o : Site → Bool} {r : ℕ} {f : Site} (hf : f ∈ box r)
    (hinf : infCluster o f) :
    ∃ w : Site, w ∉ box r ∧ (∃ k ∈ box r, Adj k w ∧ o k = true) ∧
      (openGraph o).Reachable f w ∧
      Set.Infinite {y | (withinGraph (openGraph o) (↑(box r))ᶜ).Reachable w y} := by
  classical
  let extB : Finset Site := ((box r).biUnion neighbors) \ box r
  let H : SimpleGraph Site := withinGraph (openGraph o) (↑(box r))ᶜ
  let cand : Finset Site := extB.filter fun w ↦
    (∃ k ∈ box r, Adj k w ∧ o k = true) ∧ (openGraph o).Reachable f w
  let S : Set Site := {y | (openGraph o).Reachable f y} \ (↑(box r) : Set Site)
  have hS_inf : S.Infinite := hinf.sdiff (box r).finite_toSet
  have hcov : S ⊆ ⋃ w ∈ cand, {y | H.Reachable w y} := by
    rintro y ⟨hry, hy_out⟩
    obtain ⟨π⟩ := hry
    have h' := exists_adj_reachable_withinGraph_of_walk (openGraph o) π.reverse
      (S := (↑(box r) : Set Site)ᶜ) hy_out ⟨f, by simp [SimpleGraph.Walk.support_reverse], by simp [hf]⟩
    obtain ⟨a, b, ha, hb, hab, hbs, hreach⟩ := h'
    simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at ha hb
    have hopen := openGraph_adj.mp hab
    have ha_ext : a ∈ extB := by
      simp only [extB, Finset.mem_sdiff, Finset.mem_biUnion, ha, not_false_eq_true, and_true]
      exact ⟨b, hb, (mem_neighbors_iff_adj b a).mpr (site_adj_symm hopen.1)⟩
    have hbs' : b ∈ π.support := by simpa [SimpleGraph.Walk.support_reverse] using hbs
    have hfb : (openGraph o).Reachable f b := ⟨π.takeUntil b hbs'⟩
    have hfa : (openGraph o).Reachable f a := hfb.trans (SimpleGraph.Adj.reachable hab.symm)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, cand, Finset.mem_filter]
    exact ⟨a, ⟨ha_ext, ⟨b, hb, site_adj_symm hopen.1, hopen.2.2⟩, hfa⟩, hreach.symm⟩
  by_contra hno
  push Not at hno
  have hfin : (⋃ w ∈ cand, {y | H.Reachable w y}).Finite := by
    refine cand.finite_toSet.biUnion fun w hw ↦ ?_
    obtain ⟨hwext, hkw, hfw⟩ := Finset.mem_filter.mp hw
    have hwo : w ∉ box r := (Finset.mem_sdiff.mp hwext).2
    exact hno w hwo hkw hfw
  exact hS_inf (hfin.subset hcov)

/-- A translated box `boxAt c r` forms a cut-hub with at least 3 infinite branches outside it. -/
def IsCutHub (c : Site) (r : ℕ) (o : Site → Bool) : Prop :=
  (∀ z ∈ boxAt c r, o z = true) ∧
  ∃ w : Fin 3 → Site, (∀ i, w i ∉ boxAt c r) ∧ (∀ i, ∃ k ∈ boxAt c r, Adj k (w i)) ∧
    (∀ i j, (withinGraph (openGraph o) (↑(boxAt c r))ᶜ).Reachable (w i) (w j) → i = j) ∧
    (∀ i, Set.Infinite {y | (withinGraph (openGraph o) (↑(boxAt c r))ᶜ).Reachable (w i) y})

private theorem boxAt_zero_eq (r : ℕ) : boxAt (0, 0) r = box r := by
  ext z; simp only [mem_boxAt]
  exact ⟨fun h ↦ by convert h; ext <;> simp, fun h ↦ by convert h; ext <;> simp⟩

private theorem meetsBoxK_3_openOn_cutHub {o : Site → Bool} {r : ℕ} (hm : meetsBoxK 3 r o) :
    IsCutHub (0, 0) r (openOn (box r) o) := by
  let o' := openOn (box r) o
  have hboxAt : boxAt (0, 0) r = box r := boxAt_zero_eq r
  have hall : ∀ z ∈ boxAt (0, 0) r, o' z = true := by
    intro z hz
    rw [hboxAt] at hz
    simp [o', openOn, hz]
  obtain ⟨f, hfbox, hfinf, hfdisj⟩ := hm
  have hbr : ∀ i : Fin 3, ∃ w : Site, w ∉ box r ∧ (∃ k ∈ box r, Adj k w ∧ o k = true) ∧
      (openGraph o).Reachable (f i) w ∧
      Set.Infinite {y | (withinGraph (openGraph o) (↑(box r))ᶜ).Reachable w y} :=
    fun i ↦ exit_box_branch (hfbox i) (hfinf i)
  choose w hwout hwadj hfreach hwinf using hbr
  have hout_eq : withinGraph (openGraph o') (↑(box r))ᶜ = withinGraph (openGraph o) (↑(box r))ᶜ := by
    ext a b
    simp only [withinGraph_adj, openGraph_adj, Set.mem_compl_iff, Finset.mem_coe, o', openOn]
    constructor
    · rintro ⟨⟨hab, ha, hb⟩, haout, hbout⟩
      simp [haout, hbout] at ha hb
      exact ⟨⟨hab, ha, hb⟩, haout, hbout⟩
    · rintro ⟨⟨hab, ha, hb⟩, haout, hbout⟩
      exact ⟨⟨hab, by simp [ha], by simp [hb]⟩, haout, hbout⟩
  refine ⟨hall, w, fun i ↦ ?_, fun i ↦ ?_, fun i j h ↦ ?_, fun i ↦ ?_⟩
  · simpa [hboxAt] using hwout i
  · obtain ⟨k, hk, hkw, _⟩ := hwadj i
    exact ⟨k, hboxAt ▸ hk, hkw⟩
  · rw [hboxAt, hout_eq] at h
    have hr' : (openGraph o).Reachable (w i) (w j) := h.mono (withinGraph_le _ _)
    by_contra hij
    exact hfdisj i j hij ((hfreach i).trans (hr'.trans (hfreach j).symm))
  · have hi := hwinf i
    dsimp only [o'] at hout_eq
    rw [hboxAt, hout_eq]
    exact hi

theorem isCutHub_measurable (c : Site) (r : ℕ) (p : unitInterval) :
    MeasurableSet {u : Ranks | IsCutHub c r (occupiedAt p u)} := by
  classical
  let R : Set Site := (↑(boxAt c r) : Set Site)ᶜ
  have heq : {u : Ranks | IsCutHub c r (occupiedAt p u)} =
      (⋂ z ∈ boxAt c r, {u : Ranks | occupiedAt p u z = true}) ∩
      ⋃ w : Fin 3 → Site,
        if (∀ i, w i ∉ boxAt c r) ∧ (∀ i, ∃ k ∈ boxAt c r, Adj k (w i)) then
          (⋂ i : Fin 3, ⋂ j : Fin 3,
            {u : Ranks | ¬ (withinGraph (openGraph (occupiedAt p u)) R).Reachable (w i) (w j)} ∪
            (if i = j then Set.univ else ∅)) ∩
          (⋂ i : Fin 3,
            {u : Ranks | Set.Infinite {y | (withinGraph (openGraph (occupiedAt p u)) R).Reachable (w i) y}})
        else ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      IsCutHub]
    refine and_congr Iff.rfl (exists_congr fun w ↦ ?_)
    split_ifs with hw
    · simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, h3, h4⟩
        refine ⟨fun i j ↦ ?_, h4⟩
        by_cases hij : i = j
        · right; simp [hij]
        · left; exact fun hr ↦ hij (h3 i j hr)
      · rintro ⟨h3, h4⟩
        refine ⟨hw.1, hw.2, fun i j hr ↦ ?_, h4⟩
        rcases h3 i j with hnr | hij
        · exact False.elim (hnr hr)
        · by_cases he : i = j
          · exact he
          · simp [he] at hij
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; exact hw ⟨h1, h2⟩
  rw [heq]
  have h1 : MeasurableSet (⋂ z ∈ boxAt c r, {u : Ranks | occupiedAt p u z = true}) :=
    MeasurableSet.biInter (boxAt c r).countable_toSet fun z _ ↦
      cyl_measurable (F := {z}) (P := fun o ↦ o z = true)
        (fun o o' h ho ↦ by dsimp only at ho ⊢; rw [← h z (Finset.mem_singleton_self z)]; exact ho) p
  refine h1.inter (MeasurableSet.iUnion fun w ↦ ?_)
  split_ifs
  · refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
      (MeasurableSet.iInter fun i ↦ infClusterIn_measurable R (w i) p)
    exact (not_reachable_withinGraph_measurable R (w i) (w j) p).union (by split_ifs <;> simp)
  · exact MeasurableSet.empty

private theorem isCutHub_shift {c : Site} {r : ℕ} (p : unitInterval) :
    shiftMarks c ⁻¹' {u : Ranks | IsCutHub (0, 0) r (occupiedAt p u)} =
      {u : Ranks | IsCutHub c r (occupiedAt p u)} := by
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, IsCutHub]
  have eocc : occupiedAt p (shiftMarks c u) = fun z ↦ occupiedAt p u (z + c) := rfl
  rw [eocc]
  have hbox0 : boxAt (0, 0) r = box r := by
    ext z; simp only [mem_boxAt]
    exact ⟨fun h ↦ by convert h; ext <;> simp, fun h ↦ by convert h; ext <;> simp⟩
  have hr_shift : ∀ a b : Site,
      (withinGraph (openGraph fun z ↦ occupiedAt p u (z + c)) (↑(box r))ᶜ).Reachable a b ↔
      (withinGraph (openGraph (occupiedAt p u)) (↑(boxAt c r))ᶜ).Reachable (a + c) (b + c) := by
    intro a b
    have h := reachable_withinGraph_shift (o := occupiedAt p u)
      (R := (↑(box r) : Set Site)ᶜ) (t := c) (x := a) (y := b)
    have hpre : (fun z ↦ z - c) ⁻¹' (↑(box r) : Set Site)ᶜ = (↑(boxAt c r) : Set Site)ᶜ := by
      ext z; simp [mem_boxAt]
    rw [hpre] at h
    exact h
  have hinf_shift : ∀ w : Site,
      Set.Infinite {y | (withinGraph (openGraph fun z ↦ occupiedAt p u (z + c)) (↑(box r))ᶜ).Reachable w y} ↔
      Set.Infinite {y | (withinGraph (openGraph (occupiedAt p u)) (↑(boxAt c r))ᶜ).Reachable (w + c) y} := by
    intro w
    have himg : {y | (withinGraph (openGraph (occupiedAt p u)) (↑(boxAt c r))ᶜ).Reachable (w + c) y} =
        (· + c) '' {y | (withinGraph (openGraph fun z ↦ occupiedAt p u (z + c)) (↑(box r))ᶜ).Reachable w y} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro hy
        exact ⟨y - c, (hr_shift w (y - c)).mpr (by simpa [sub_add_cancel] using hy), sub_add_cancel y c⟩
      · rintro ⟨z, hz, rfl⟩
        exact (hr_shift w z).mp hz
    rw [himg]
    exact (Set.infinite_image_iff (add_left_injective c).injOn).symm
  rw [hbox0]
  constructor
  · rintro ⟨hall, w, hw1, hw2, hw3, hw4⟩
    refine ⟨fun z hz ↦ ?_, fun i ↦ w i + c, fun i ↦ ?_, fun i ↦ ?_, fun i j h ↦ ?_, fun i ↦ ?_⟩
    · simpa [sub_add_cancel] using hall (z - c) (mem_boxAt.mp hz)
    · intro hmem
      exact hw1 i (by simpa [add_sub_cancel_right] using mem_boxAt.mp hmem)
    · rcases hw2 i with ⟨k, hk, hkw⟩
      exact ⟨k + c, mem_boxAt.mpr (by simpa [add_sub_cancel_right] using hk), adj_shift.mp hkw⟩
    · exact hw3 i j ((hr_shift (w i) (w j)).mpr h)
    · exact (hinf_shift (w i)).mp (hw4 i)
  · rintro ⟨hall, w, hw1, hw2, hw3, hw4⟩
    refine ⟨fun z hz ↦ ?_, fun i ↦ w i - c, fun i ↦ ?_, fun i ↦ ?_, fun i j h ↦ ?_, fun i ↦ ?_⟩
    · exact hall (z + c) (mem_boxAt.mpr (by simpa [add_sub_cancel_right] using hz))
    · intro hmem
      exact hw1 i (mem_boxAt.mpr (by simpa [sub_add_cancel] using hmem))
    · rcases hw2 i with ⟨k, hk, hkw⟩
      exact ⟨k - c, mem_boxAt.mp hk, (adj_shift (t := c)).mpr (by simpa [sub_add_cancel] using hkw)⟩
    · have h' := (hr_shift (w i - c) (w j - c)).mp (by simpa [sub_add_cancel] using h)
      rw [sub_add_cancel, sub_add_cancel] at h'
      exact hw3 i j h'
    · exact (hinf_shift (w i - c)).mpr (by simpa [sub_add_cancel] using hw4 i)

private theorem boxAt_connected_open (c : Site) (r : ℕ) {o : Site → Bool}
    (hall : ∀ z ∈ boxAt c r, o z = true) {x y : Site} (hx : x ∈ boxAt c r) (hy : y ∈ boxAt c r) :
    (withinGraph (openGraph o) ↑(boxAt c r)).Reachable x y := by
  have hx' : x - c ∈ box r := mem_boxAt.mp hx
  have hy' : y - c ∈ box r := mem_boxAt.mp hy
  obtain ⟨l, hl, hlast⟩ := (reachable_iff_exists_isWalk _ _ _).mp (box_connected r (x - c) hx' (y - c) hy')
  refine (reachable_iff_exists_isWalk _ x y).mpr ⟨l.map (· + c), ?_, ?_⟩
  · have aux : ∀ (a : Site) (l : List Site), a ∈ box r →
        IsWalk (withinGraph siteGraph ↑(box r)).Adj a l →
        IsWalk (withinGraph (openGraph o) ↑(boxAt c r)).Adj (a + c) (l.map (· + c)) := by
      intro a l ha hw
      induction l generalizing a with
      | nil => trivial
      | cons b rest ih =>
        obtain ⟨hab, hrest⟩ := hw
        simp only [withinGraph_adj, Finset.mem_coe] at hab
        have hbc : b + c ∈ boxAt c r := mem_boxAt.mpr (by simpa using hab.2.2)
        have hac : a + c ∈ boxAt c r := mem_boxAt.mpr (by simpa using hab.2.1)
        exact ⟨⟨⟨adj_shift.mp hab.1, hall _ hac, hall _ hbc⟩, hac, hbc⟩, ih b hab.2.2 hrest⟩
    simpa [sub_add_cancel] using aux (x - c) l hx' hl
  · have aux_last : ∀ (a : Site) (l : List Site), lastOf (a + c) (l.map (· + c)) = lastOf a l + c := by
      intro a l
      induction l generalizing a with
      | nil => rfl
      | cons b rest ih => exact ih b
    have e : (x - c) + c = x := sub_add_cancel x c
    have h0 := aux_last (x - c) l
    rw [e] at h0
    rw [h0, hlast, sub_add_cancel]

private theorem cutHub_isHub_in_box {c : Site} {r M : ℕ} {o : Site → Bool}
    (hM : 1 ≤ M) (hsub : boxAt c r ⊆ box (M - 1)) (hcut : IsCutHub c r o) :
    IsHub (withinGraph (openGraph o) ↑(box M)) (box M \ box (M - 1)) (boxAt c r) := by
  let G_M := withinGraph (openGraph o) ↑(box M)
  let L_M := box M \ box (M - 1)
  obtain ⟨hall, w, hwout, hwadj, hwdisj, hwinf⟩ := hcut
  have hsubM : boxAt c r ⊆ box M := hsub.trans (box_mono (by omega))
  refine ⟨⟨c, ?_⟩, ?_, ?_, w, hwout, ?_, ?_, ?_⟩
  · rw [mem_boxAt]
    have h0 : c - c = (0, 0) := by ext <;> simp
    rw [h0]
    exact zero_mem_box r
  · rw [Finset.disjoint_left]
    intro z hz hzl
    exact (Finset.mem_sdiff.mp hzl).2 (hsub hz)
  · intro x hx y hy
    refine (boxAt_connected_open c r hall hx hy).mono ?_
    intro a b hab
    simp only [withinGraph_adj, Finset.mem_coe] at hab ⊢
    exact ⟨⟨hab.1, hsubM hab.2.1, hsubM hab.2.2⟩, hab.2.1, hab.2.2⟩
  · intro i
    obtain ⟨k, hk, hkw⟩ := hwadj i
    have hkM : k ∈ box M := hsubM hk
    have hk_prev : k ∈ box (M - 1) := hsub hk
    have hwM : w i ∈ box M := by
      have hd := adj_step_bound hkw
      rw [mem_box] at hk_prev ⊢
      omega
    have hw_open : o (w i) = true := by
      obtain ⟨y, hy⟩ := (infinite_reachable_iff _ (w i)).mp (hwinf i) ((w i).1.natAbs + (w i).2.natAbs + 1)
      obtain ⟨π⟩ := hy.2
      cases π with
      | nil => omega
      | cons h _ =>
        simp only [withinGraph_adj, openGraph_adj] at h
        exact h.1.2.1
    exact ⟨k, hk, ⟨⟨hkw, hall k hk, hw_open⟩, hkM, hwM⟩⟩
  · intro i j hij
    apply hwdisj i j
    refine hij.mono ?_
    intro a b hab
    simp only [withinGraph_adj, Set.mem_compl_iff, Finset.mem_coe] at hab ⊢
    exact ⟨hab.1.1, hab.2.1, hab.2.2⟩
  · intro i
    obtain ⟨k, hk, hkw⟩ := hwadj i
    have hk_prev : k ∈ box (M - 1) := hsub hk
    have hd := adj_step_bound hkw
    have hwM : w i ∈ box M := by
      rw [mem_box] at hk_prev ⊢
      omega
    by_cases hwiL : w i ∈ L_M
    · exact ⟨w i, hwiL, SimpleGraph.Reachable.refl _⟩
    · have hwi_prev : w i ∈ box (M - 1) := by
        simp only [L_M, Finset.mem_sdiff] at hwiL
        by_contra hn
        exact hwiL ⟨hwM, hn⟩
      let H := withinGraph (openGraph o) (↑(boxAt c r) : Set Site)ᶜ
      obtain ⟨y, hy_out, hry⟩ : ∃ y, y ∉ box (M - 1) ∧ H.Reachable (w i) y := by
        obtain ⟨y, hyM, hry⟩ := (infinite_reachable_iff H (w i)).mp (hwinf i) (2 * M + 1)
        refine ⟨y, fun hybox ↦ ?_, hry⟩
        rw [mem_box] at hybox
        omega
      obtain ⟨π⟩ := hry
      obtain ⟨a, ℓ, ha, hℓ, haℓ, -, hr⟩ :=
        exists_adj_reachable_withinGraph_of_walk H π (S := ↑(box (M - 1)))
          (Finset.mem_coe.mpr hwi_prev) ⟨y, π.end_mem_support, by simpa using hy_out⟩
      have ha_box : a ∈ box (M - 1) := Finset.mem_coe.mp ha
      have hℓ_not : ℓ ∉ box (M - 1) := hℓ
      have hd' := adj_step_bound (openGraph_adj.mp (withinGraph_adj.mp haℓ).1).1
      have hℓM : ℓ ∈ box M := by
        rw [mem_box] at ha_box ⊢
        omega
      refine ⟨ℓ, Finset.mem_sdiff.mpr ⟨hℓM, hℓ_not⟩, ?_⟩
      have hsub_walk : withinGraph H ↑(box (M - 1)) ≤ withinGraph G_M (↑(boxAt c r) : Set Site)ᶜ := by
        intro u v huv
        simp only [H, G_M, withinGraph_adj, Set.mem_compl_iff, Finset.mem_coe] at huv ⊢
        exact ⟨⟨huv.1.1, (box_mono (by omega : M - 1 ≤ M)) huv.2.1,
          (box_mono (by omega : M - 1 ≤ M)) huv.2.2⟩, huv.1.2.1, huv.1.2.2⟩
      have haM : a ∈ box M := box_mono (by omega : M - 1 ≤ M) ha_box
      have haℓ' : (withinGraph G_M (↑(boxAt c r) : Set Site)ᶜ).Adj a ℓ := by
        simp only [G_M, withinGraph_adj, Set.mem_compl_iff, Finset.mem_coe] at haℓ ⊢
        exact ⟨⟨haℓ.1, haM, hℓM⟩, haℓ.2.1, haℓ.2.2⟩
      exact (hr.mono hsub_walk).trans haℓ'.reachable

private theorem case2_atLeast3_contradiction (p : unitInterval) (hp : 0 < (p : ℝ))
    (h3 : marks.real {u : Ranks | atLeastKInf 3 (occupiedAt p u)} = 1) : False := by
  classical
  obtain ⟨r, hr⟩ := exists_meetsBoxK_pos 3 p h3
  have htol := insertion_tolerance (box r) p (P := IsCutHub (0, 0) r) (isCutHub_measurable (0, 0) r p)
  have hsub_tol : {u : Ranks | meetsBoxK 3 r (occupiedAt p u)} ⊆
      {u : Ranks | IsCutHub (0, 0) r (openOn (box r) (occupiedAt p u))} :=
    fun _ hm ↦ meetsBoxK_3_openOn_cutHub hm
  have hcut_pos : 0 < marks.real {u : Ranks | IsCutHub (0, 0) r (occupiedAt p u)} :=
    (mul_pos (pow_pos hp _) (hr.trans_le (measureReal_mono hsub_tol (measure_ne_top _ _)))).trans_le htol
  set α : ℝ := marks.real {u : Ranks | IsCutHub (0, 0) r (occupiedAt p u)} with hα_def
  let step : ℤ := 2 * (r : ℤ) + 3
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt ((8 * ((2 * (r : ℝ) + 3) + (r : ℝ) + 2)) / (4 * α))
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    have : (0 : ℝ) < 8 * ((2 * (r : ℝ) + 3) + (r : ℝ) + 2) / (4 * α) := by positivity
    linarith
  let M : ℕ := k * (2 * r + 3) + r + 2
  have hM1 : 1 ≤ M := by omega
  let grid : Finset (ℤ × ℤ) := Finset.Ico (-(k : ℤ)) k ×ˢ Finset.Ico (-(k : ℤ)) k
  let toCenter : ℤ × ℤ → Site := fun q ↦ (q.1 * step, q.2 * step)
  have hinj : Function.Injective toCenter := by
    intro a b hab
    simp only [toCenter, Prod.mk.injEq] at hab
    have hstep : step ≠ 0 := by omega
    exact Prod.ext (mul_right_cancel₀ hstep hab.1) (mul_right_cancel₀ hstep hab.2)
  let centers : Finset Site := grid.image toCenter
  have hcenters_card : centers.card = (2 * k) ^ 2 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp only [grid, Finset.card_product, Int.card_Ico]
    have e : ((k : ℤ) - -(k : ℤ)).toNat = 2 * k := by omega
    rw [e]; ring
  have hsub_prev : ∀ c ∈ centers, boxAt c r ⊆ box (M - 1) := by
    intro c hc z hz
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hc
    simp only [grid, Finset.mem_product, Finset.mem_Ico] at hij
    rw [mem_boxAt, mem_box] at hz
    simp only [toCenter, Prod.fst_sub, Prod.snd_sub] at hz
    rw [mem_box]
    have hstep_pos : (0 : ℤ) < step := by omega
    have hi_le : |i| ≤ k := abs_le.mpr ⟨by omega, by omega⟩
    have hj_le : |j| ≤ k := abs_le.mpr ⟨by omega, by omega⟩
    have h1 : |i * step| ≤ k * step := by
      rw [abs_mul, abs_of_pos hstep_pos]
      exact mul_le_mul_of_nonneg_right hi_le (le_of_lt hstep_pos)
    have h2 : |j * step| ≤ k * step := by
      rw [abs_mul, abs_of_pos hstep_pos]
      exact mul_le_mul_of_nonneg_right hj_le (le_of_lt hstep_pos)
    have hMval : ((M - 1 : ℕ) : ℤ) = k * step + r + 1 := by
      rw [Int.ofNat_sub hM1]
      simp only [M, step]
      push_cast
      ring
    rw [hMval]
    have h1' : -(k * step) ≤ i * step ∧ i * step ≤ k * step := abs_le.mp h1
    have h2' : -(k * step) ≤ j * step ∧ j * step ≤ k * step := abs_le.mp h2
    omega
  have hdisj_box : ∀ c₁ ∈ centers, ∀ c₂ ∈ centers, c₁ ≠ c₂ → Disjoint (boxAt c₁ r) (boxAt c₂ r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := Finset.mem_image.mp hc₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_boxAt, mem_box] at hz₁ hz₂
    simp only [toCenter, Prod.fst_sub, Prod.snd_sub] at hz₁ hz₂
    have hdx : |(i₁ - i₂) * step| ≤ 2 * (r : ℤ) := by
      have ha1 : |z.1 - i₁ * step| ≤ r := abs_le.mpr ⟨by omega, by omega⟩
      have ha2 : |z.1 - i₂ * step| ≤ r := abs_le.mpr ⟨by omega, by omega⟩
      calc |(i₁ - i₂) * step| = |i₁ * step - i₂ * step| := by ring_nf
        _ = |(z.1 - i₂ * step) - (z.1 - i₁ * step)| := by ring_nf
        _ ≤ |z.1 - i₂ * step| + |z.1 - i₁ * step| := abs_sub _ _
        _ ≤ r + r := add_le_add ha2 ha1
        _ = 2 * r := by ring
    have hdy : |(j₁ - j₂) * step| ≤ 2 * (r : ℤ) := by
      have hb1 : |z.2 - j₁ * step| ≤ r := abs_le.mpr ⟨by omega, by omega⟩
      have hb2 : |z.2 - j₂ * step| ≤ r := abs_le.mpr ⟨by omega, by omega⟩
      calc |(j₁ - j₂) * step| = |j₁ * step - j₂ * step| := by ring_nf
        _ = |(z.2 - j₂ * step) - (z.2 - j₁ * step)| := by ring_nf
        _ ≤ |z.2 - j₂ * step| + |z.2 - j₁ * step| := abs_sub _ _
        _ ≤ r + r := add_le_add hb2 hb1
        _ = 2 * r := by ring
    have hstep_pos : (0 : ℤ) < step := by omega
    rw [abs_mul, abs_of_pos hstep_pos] at hdx hdy
    have hi : i₁ = i₂ := by
      by_contra h
      have : 1 ≤ |i₁ - i₂| := Int.one_le_abs (sub_ne_zero.mpr h)
      nlinarith
    have hj : j₁ = j₂ := by
      by_contra h
      have : 1 ≤ |j₁ - j₂| := Int.one_le_abs (sub_ne_zero.mpr h)
      nlinarith
    exact hne (by subst hi; subst hj; rfl)
  have hpoint : ∀ u : Ranks,
      (∑ c ∈ centers, ({v : Ranks | IsCutHub c r (occupiedAt p v)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) ≤
        ((8 * M : ℕ) : ℝ≥0∞) := by
    intro u
    let 𝓚 : Finset (Finset Site) :=
      (centers.filter fun c ↦ IsCutHub c r (occupiedAt p u)).image (fun c ↦ boxAt c r)
    have hbox_inj : Set.InjOn (fun c ↦ boxAt c r) (centers.filter fun c ↦ IsCutHub c r (occupiedAt p u)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      dsimp only at heq
      by_contra hne
      have hd := hdisj_box c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne
      rw [heq, Finset.disjoint_self_iff_empty] at hd
      have hc2 : c₂ ∈ boxAt c₂ r := by
        rw [mem_boxAt, show c₂ - c₂ = (0, 0) from by ext <;> simp]
        exact zero_mem_box r
      rw [hd] at hc2
      simp at hc2
    have hsum_eq :
        (∑ c ∈ centers, ({v : Ranks | IsCutHub c r (occupiedAt p v)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) =
          (𝓚.card : ℝ≥0∞) := by
      have himg : (Finset.image (fun c ↦ boxAt c r) (centers.filter fun c ↦ IsCutHub c r (occupiedAt p u))).card =
          (centers.filter fun c ↦ IsCutHub c r (occupiedAt p u)).card :=
        Finset.card_image_of_injOn hbox_inj
      dsimp [𝓚]
      rw [himg]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    by_cases hne : 𝓚.Nonempty
    · have hcard := card_add_two_le_card_of_isHub (withinGraph (openGraph (occupiedAt p u)) ↑(box M))
        (box M \ box (M - 1)) 𝓚 hne ?_ ?_
      · have hb : (box M \ box (M - 1)).card ≤ 8 * M := box_sdiff_card M hM1
        exact_mod_cast (by omega : 𝓚.card ≤ 8 * M)
      · intro K₁ hK₁ K₂ hK₂ hneK
        obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hK₁
        obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hK₂
        have hcne : c₁ ≠ c₂ := fun h ↦ hneK (by subst h; rfl)
        exact hdisj_box c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hcne
      · intro K hK
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
        obtain ⟨hc_in, hcut⟩ := Finset.mem_filter.mp hc
        exact cutHub_isHub_in_box hM1 (hsub_prev c hc_in) hcut
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hprob : ∀ c : Site, marks {u : Ranks | IsCutHub c r (occupiedAt p u)} =
      marks {u : Ranks | IsCutHub (0, 0) r (occupiedAt p u)} := by
    intro c
    rw [← isCutHub_shift p,
      (shiftMarks_preserving c).measure_preimage (isCutHub_measurable (0, 0) r p).nullMeasurableSet]
  have hint_le : ∑ c ∈ centers, marks {u : Ranks | IsCutHub c r (occupiedAt p u)} ≤ ((8 * M : ℕ) : ℝ≥0∞) := by
    have hlin : ∑ c ∈ centers, marks {u : Ranks | IsCutHub c r (occupiedAt p u)} =
        ∫⁻ u, ∑ c ∈ centers, ({v : Ranks | IsCutHub c r (occupiedAt p v)}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u ∂marks := by
      rw [lintegral_finsetSum _ fun c _ ↦ measurable_const.indicator (isCutHub_measurable c r p)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [lintegral_indicator (isCutHub_measurable c r p)]
      simp
    rw [hlin]
    calc (∫⁻ u, ∑ c ∈ centers, ({v : Ranks | IsCutHub c r (occupiedAt p v)}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u ∂marks)
        ≤ ∫⁻ _u, ((8 * M : ℕ) : ℝ≥0∞) ∂marks := lintegral_mono hpoint
      _ = ((8 * M : ℕ) : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
  rw [Finset.sum_congr rfl (fun c _ ↦ hprob c), Finset.sum_const, nsmul_eq_mul, hcenters_card] at hint_le
  have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top (8 * M)) hint_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  have hineq : (4 * α) * (k : ℝ) ^ 2 ≤ 8 * ((k : ℝ) * (2 * (r : ℝ) + 3) + (r : ℝ) + 2) := by
    change (((2 * k) ^ 2 : ℕ) : ℝ) * α ≤ ((8 * M : ℕ) : ℝ) at hreal
    have h4 : (4 * α) * (k : ℝ) ^ 2 = (((2 * k) ^ 2 : ℕ) : ℝ) * α := by push_cast; ring
    have h8 : 8 * ((k : ℝ) * (2 * (r : ℝ) + 3) + (r : ℝ) + 2) = ((8 * M : ℕ) : ℝ) := by
      simp only [M]; push_cast; ring
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2 : 8 * ((k : ℝ) * (2 * (r : ℝ) + 3) + (r : ℝ) + 2) ≤
      8 * ((2 * (r : ℝ) + 3) + (r : ℝ) + 2) * (k : ℝ) := by
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have h3' : (4 * α) * (k : ℝ) ≤ 8 * ((2 * (r : ℝ) + 3) + (r : ℝ) + 2) := by
    nlinarith
  have : 8 * ((2 * (r : ℝ) + 3) + (r : ℝ) + 2) < (4 * α) * (k : ℝ) := by
    exact (div_lt_iff₀' (by positivity : (0 : ℝ) < 4 * α)).mp hk
  linarith

/-- **Burton–Keane uniqueness** for nearest-neighbour site percolation on `ℤ²` at `0 < p < 1`. -/
theorem ae_atMostOneInf (p : unitInterval) (hp : 0 < (p : ℝ)) :
    marks.real {u : Ranks | atMostOneInf (occupiedAt p u)} = 1 := by
  by_contra hne
  have h01 := atLeastKInf_zero_one 2 p
  have hc : {u : Ranks | atMostOneInf (occupiedAt p u)} = {u : Ranks | atLeastKInf 2 (occupiedAt p u)}ᶜ := rfl
  rw [hc, measureReal_compl (atLeastKInf_measurable 2 p), probReal_univ] at hne
  rcases h01 with h0 | h1
  · exact hne (by linarith)
  · rcases atLeastKInf_zero_one 3 p with h30 | h31
    · exact case1_atLeast2_contradiction p hp h1 h30
    · exact case2_atLeast3_contradiction p hp h31

end SquareSite.Duality


