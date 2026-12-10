module

public import SquareSite.Upper.DiffSub.TileBitmask34
public import SquareSite.Upper.DiffSub.TileFlow
import Mathlib.Tactic

/-!
# Certificate Verification Bridge for Overlapping `3×4` Differential Substitution

Connects the torus cycle probability (`torusCycleInd n`), its site and switch partial
derivatives (`dSite`, `dSwitch`), checkerboard marginalization, `3×4` bitmask class
aggregation (`BucketCounts`), degree-17 integer Bernstein polynomials (`evalUZ`),
and the pure-`Int` Hasse-DAG flow lemma (`sum_mul_nonpos_of_int_trie`).
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

/-! ### 1. Torus derivatives as `3×4` tile expectations of `gTile` -/

private theorem sum_comm4 {α β γ δ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (wd : δ → ℝ)
    (F : α → β → γ → δ → ℝ) :
    (∑ a ∈ A, wa a * ∑ b ∈ B, wb b * ∑ c ∈ C, wc c * ∑ d ∈ D, wd d * F a b c d) =
    (∑ c ∈ C, wc c * ∑ d ∈ D, wd d * ∑ a ∈ A, wa a * ∑ b ∈ B, wb b * F a b c d) := by
  simp_rw [Finset.mul_sum]
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, wa a * (wb b * (wc c * (wd d * F a b c d)))
      = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, wa a * (wb b * (wc c * (wd d * F a b c d))) := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, wa a * (wb b * (wc c * (wd d * F a b c d))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, wa a * (wb b * (wc c * (wd d * F a b c d))) := by
        apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, wc c * (wd d * (wa a * (wb b * F a b c d))) := by
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro d _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _; ring

private theorem card_image_sdiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Finset α) :
    (s.image f \ t.image f).card = (s \ t).card := by
  have : s.image f \ t.image f = (s \ t).image f := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hnt⟩
      exact ⟨x, ⟨hx, fun hxt ↦ hnt ⟨x, hxt, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxs, hxt⟩, rfl⟩
      exact ⟨⟨x, hxs, rfl⟩, fun ⟨x', hx', hxx⟩ ↦ hxt (hf hxx ▸ hx')⟩
  rw [this, Finset.card_image_of_injective _ hf]

private theorem prodMean_image_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) {f : α → β} (hf : Function.Injective f) (p : ℝ) (g : Finset β → ℝ) :
    prodMean (D.image f) p g = prodMean D p (fun a ↦ g (a.image f)) := by
  unfold prodMean
  symm
  rw [Finset.sum_bij (fun a _ ↦ a.image f)]
  · intro a ha; rw [Finset.mem_powerset] at ha ⊢; exact Finset.image_subset_image ha
  · intro a₁ _ a₂ _ h; exact Finset.image_injective hf h
  · intro a' ha'
    rw [Finset.mem_powerset] at ha'
    obtain ⟨a, ha, rfl⟩ := Finset.subset_image_iff.mp ha'
    exact ⟨a, Finset.mem_powerset.mpr ha, rfl⟩
  · intro a _
    rw [Finset.card_image_of_injective a hf, card_image_sdiff hf]

theorem dSite_torusCycle_eq_tile {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (v : TileSite 3 4) (p s : ℝ) :
    dSite (Finset.univ : Finset (Torus n)) Finset.univ (embSite n v) p s (torusCycleInd n) =
      coordDeriv (Finset.univ : Finset (TileSite 3 4)) v p
        (fun a ↦ prodMean (Finset.univ : Finset (TileSwitch 3 4)) s
          (fun b ↦ gTile n 3 4 p s a b)) := by
  have hT : embTileSites n 3 4 ⊆ (Finset.univ : Finset (Torus n)) := Finset.subset_univ _
  have hQT : embTileSwitches n 3 4 ⊆ (Finset.univ : Finset (Torus n)) := Finset.subset_univ _
  have hv : embSite n v ∈ embTileSites n 3 4 :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  rw [dSite_split hT hQT hv]
  have hinjV : Function.Injective (embSite n (Lx := 3) (Ly := 4)) := embSite_inj (by omega)
  have hinjQ : Function.Injective (embSwitch n (Lx := 3) (Ly := 4)) := embSwitch_inj (by omega)
  have hinner : ∀ (aOut bOut : Finset (Torus n)),
      dSite (embTileSites n 3 4) (embTileSwitches n 3 4) (embSite n v) p s
        (fun aIn bIn ↦ torusCycleInd n (aIn ∪ aOut) (bIn ∪ bOut)) =
      coordDeriv (Finset.univ : Finset (TileSite 3 4)) v p
        (fun a ↦ prodMean (Finset.univ : Finset (TileSwitch 3 4)) s
          (fun b ↦ torusCycleInd n (a.image (embSite n) ∪ aOut)
            (b.image (embSwitch n) ∪ bOut))) := by
    intro aOut bOut
    unfold dSite coordDeriv embTileSites embTileSwitches
    rw [← Finset.image_erase hinjV, prodMean_image_inj _ hinjV]
    apply prodMean_congr; intro a _
    dsimp only
    rw [← Finset.image_insert, prodMean_image_inj _ hinjQ, prodMean_image_inj _ hinjQ]
  unfold switchMean
  rw [prodMean_congr (fun aOut _ ↦ prodMean_congr (fun bOut _ ↦ hinner aOut bOut))]
  unfold coordDeriv prodMean gTile switchMean
  have hsub1 : ∀ (aOut bOut : Finset (Torus n)),
      (∑ a ∈ ((Finset.univ : Finset (TileSite 3 4)).erase v).powerset,
        (p ^ a.card * (1 - p) ^ (((Finset.univ : Finset (TileSite 3 4)).erase v) \ a).card) *
        ((∑ b ∈ (Finset.univ : Finset (TileSwitch 3 4)).powerset,
            (s ^ b.card * (1 - s) ^ ((Finset.univ : Finset (TileSwitch 3 4)) \ b).card) *
            torusCycleInd n ((insert v a).image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut)) -
         (∑ b ∈ (Finset.univ : Finset (TileSwitch 3 4)).powerset,
            (s ^ b.card * (1 - s) ^ ((Finset.univ : Finset (TileSwitch 3 4)) \ b).card) *
            torusCycleInd n (a.image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut)))) =
      ∑ a ∈ ((Finset.univ : Finset (TileSite 3 4)).erase v).powerset,
        (p ^ a.card * (1 - p) ^ (((Finset.univ : Finset (TileSite 3 4)).erase v) \ a).card) *
        ∑ b ∈ (Finset.univ : Finset (TileSwitch 3 4)).powerset,
          (s ^ b.card * (1 - s) ^ ((Finset.univ : Finset (TileSwitch 3 4)) \ b).card) *
          (torusCycleInd n ((insert v a).image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut) -
           torusCycleInd n (a.image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut)) := by
    intro aOut bOut
    apply Finset.sum_congr rfl; intro a _
    congr 1; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _; ring
  have hsub2 : ∀ (a : Finset (TileSite 3 4)),
      ((∑ b ∈ (Finset.univ : Finset (TileSwitch 3 4)).powerset,
          (s ^ b.card * (1 - s) ^ ((Finset.univ : Finset (TileSwitch 3 4)) \ b).card) *
          ∑ aOut ∈ (Finset.univ \ embTileSites n 3 4).powerset,
            (p ^ aOut.card * (1 - p) ^ ((Finset.univ \ embTileSites n 3 4) \ aOut).card) *
            ∑ bOut ∈ (Finset.univ \ embTileSwitches n 3 4).powerset,
              (s ^ bOut.card * (1 - s) ^ ((Finset.univ \ embTileSwitches n 3 4) \ bOut).card) *
              torusCycleInd n ((insert v a).image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut)) -
       (∑ b ∈ (Finset.univ : Finset (TileSwitch 3 4)).powerset,
          (s ^ b.card * (1 - s) ^ ((Finset.univ : Finset (TileSwitch 3 4)) \ b).card) *
          ∑ aOut ∈ (Finset.univ \ embTileSites n 3 4).powerset,
            (p ^ aOut.card * (1 - p) ^ ((Finset.univ \ embTileSites n 3 4) \ aOut).card) *
            ∑ bOut ∈ (Finset.univ \ embTileSwitches n 3 4).powerset,
              (s ^ bOut.card * (1 - s) ^ ((Finset.univ \ embTileSwitches n 3 4) \ bOut).card) *
              torusCycleInd n (a.image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut))) =
      ∑ b ∈ (Finset.univ : Finset (TileSwitch 3 4)).powerset,
        (s ^ b.card * (1 - s) ^ ((Finset.univ : Finset (TileSwitch 3 4)) \ b).card) *
        ∑ aOut ∈ (Finset.univ \ embTileSites n 3 4).powerset,
          (p ^ aOut.card * (1 - p) ^ ((Finset.univ \ embTileSites n 3 4) \ aOut).card) *
          ∑ bOut ∈ (Finset.univ \ embTileSwitches n 3 4).powerset,
            (s ^ bOut.card * (1 - s) ^ ((Finset.univ \ embTileSwitches n 3 4) \ bOut).card) *
            (torusCycleInd n ((insert v a).image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut) -
             torusCycleInd n (a.image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut)) := by
    intro a
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro aOut _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro bOut _; ring
  dsimp only
  trans (∑ aOut ∈ (Finset.univ \ embTileSites n 3 4).powerset,
      (p ^ aOut.card * (1 - p) ^ ((Finset.univ \ embTileSites n 3 4) \ aOut).card) *
      ∑ bOut ∈ (Finset.univ \ embTileSwitches n 3 4).powerset,
        (s ^ bOut.card * (1 - s) ^ ((Finset.univ \ embTileSwitches n 3 4) \ bOut).card) *
        ∑ a ∈ ((Finset.univ : Finset (TileSite 3 4)).erase v).powerset,
          (p ^ a.card * (1 - p) ^ (((Finset.univ : Finset (TileSite 3 4)).erase v) \ a).card) *
          ∑ b ∈ (Finset.univ : Finset (TileSwitch 3 4)).powerset,
            (s ^ b.card * (1 - s) ^ ((Finset.univ : Finset (TileSwitch 3 4)) \ b).card) *
            (torusCycleInd n ((insert v a).image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut) -
             torusCycleInd n (a.image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut)))
  · apply Finset.sum_congr rfl; intro aOut _
    exact congrArg _ (Finset.sum_congr rfl fun bOut _ ↦ congrArg _ (hsub1 aOut bOut))
  · rw [sum_comm4]
    apply Finset.sum_congr rfl; intro a _
    exact congrArg _ (hsub2 a).symm

theorem dSwitch_torusCycle_eq_tile {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (q : TileSwitch 3 4) (p s : ℝ) :
    dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (embSwitch n q) p s (torusCycleInd n) =
      prodMean (Finset.univ : Finset (TileSite 3 4)) p
        (fun a ↦ coordDeriv (Finset.univ : Finset (TileSwitch 3 4)) q s
          (fun b ↦ gTile n 3 4 p s a b)) := by
  have hT : embTileSites n 3 4 ⊆ (Finset.univ : Finset (Torus n)) := Finset.subset_univ _
  have hQT : embTileSwitches n 3 4 ⊆ (Finset.univ : Finset (Torus n)) := Finset.subset_univ _
  have hq : embSwitch n q ∈ embTileSwitches n 3 4 :=
    Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
  rw [dSwitch_split hT hQT hq]
  have hinjV : Function.Injective (embSite n (Lx := 3) (Ly := 4)) := embSite_inj (by omega)
  have hinjQ : Function.Injective (embSwitch n (Lx := 3) (Ly := 4)) := embSwitch_inj (by omega)
  have hinner : ∀ (aOut bOut : Finset (Torus n)),
      dSwitch (embTileSites n 3 4) (embTileSwitches n 3 4) (embSwitch n q) p s
        (fun aIn bIn ↦ torusCycleInd n (aIn ∪ aOut) (bIn ∪ bOut)) =
      prodMean (Finset.univ : Finset (TileSite 3 4)) p
        (fun a ↦ coordDeriv (Finset.univ : Finset (TileSwitch 3 4)) q s
          (fun b ↦ torusCycleInd n (a.image (embSite n) ∪ aOut)
            (b.image (embSwitch n) ∪ bOut))) := by
    intro aOut bOut
    unfold dSwitch coordDeriv embTileSites embTileSwitches
    rw [prodMean_image_inj _ hinjV]
    apply prodMean_congr; intro a _
    rw [← Finset.image_erase hinjQ, prodMean_image_inj _ hinjQ]
    apply prodMean_congr; intro b _
    rw [← Finset.image_insert]
  unfold switchMean
  rw [prodMean_congr (fun aOut _ ↦ prodMean_congr (fun bOut _ ↦ hinner aOut bOut))]
  unfold coordDeriv prodMean gTile switchMean
  have hsub2 : ∀ (a : Finset (TileSite 3 4)) (b : Finset (TileSwitch 3 4)),
      ((∑ aOut ∈ (Finset.univ \ embTileSites n 3 4).powerset,
          (p ^ aOut.card * (1 - p) ^ ((Finset.univ \ embTileSites n 3 4) \ aOut).card) *
          ∑ bOut ∈ (Finset.univ \ embTileSwitches n 3 4).powerset,
            (s ^ bOut.card * (1 - s) ^ ((Finset.univ \ embTileSwitches n 3 4) \ bOut).card) *
            torusCycleInd n (a.image (embSite n) ∪ aOut) ((insert q b).image (embSwitch n) ∪ bOut)) -
       (∑ aOut ∈ (Finset.univ \ embTileSites n 3 4).powerset,
          (p ^ aOut.card * (1 - p) ^ ((Finset.univ \ embTileSites n 3 4) \ aOut).card) *
          ∑ bOut ∈ (Finset.univ \ embTileSwitches n 3 4).powerset,
            (s ^ bOut.card * (1 - s) ^ ((Finset.univ \ embTileSwitches n 3 4) \ bOut).card) *
            torusCycleInd n (a.image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut))) =
      ∑ aOut ∈ (Finset.univ \ embTileSites n 3 4).powerset,
        (p ^ aOut.card * (1 - p) ^ ((Finset.univ \ embTileSites n 3 4) \ aOut).card) *
        ∑ bOut ∈ (Finset.univ \ embTileSwitches n 3 4).powerset,
          (s ^ bOut.card * (1 - s) ^ ((Finset.univ \ embTileSwitches n 3 4) \ bOut).card) *
          (torusCycleInd n (a.image (embSite n) ∪ aOut) ((insert q b).image (embSwitch n) ∪ bOut) -
           torusCycleInd n (a.image (embSite n) ∪ aOut) (b.image (embSwitch n) ∪ bOut)) := by
    intro a b
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro aOut _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro bOut _; ring
  dsimp only
  rw [sum_comm4]
  apply Finset.sum_congr rfl; intro a _; congr 1
  apply Finset.sum_congr rfl; intro b _; congr 1
  exact (hsub2 a b).symm

/-! ### 2. Expanding `coordDeriv` and checkerboard marginalization -/

theorem coordDeriv_eq_sum_powerset {α : Type*} [DecidableEq α]
    (D : Finset α) {z : α} (hz : z ∈ D) (p : ℝ) (f : Finset α → ℝ) :
    coordDeriv D z p f =
      ∑ a ∈ D.powerset,
        (if z ∈ a then p ^ (a.card - 1) * (1 - p) ^ (D.card - a.card)
         else -(p ^ a.card * (1 - p) ^ (D.card - 1 - a.card))) * f a := by
  unfold coordDeriv prodMean
  have hsplit : D.powerset =
      (D.erase z).powerset.image (insert z) ∪ (D.erase z).powerset := by
    ext a
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ha
      by_cases hza : z ∈ a
      · left; exact ⟨a.erase z, Finset.erase_subset_erase z ha, Finset.insert_erase hza⟩
      · right; exact Finset.subset_erase.mpr ⟨ha, hza⟩
    · rintro (⟨b, hb, rfl⟩ | hb)
      · exact Finset.insert_subset hz (hb.trans (Finset.erase_subset z D))
      · exact hb.trans (Finset.erase_subset z D)
  have hdisj : Disjoint ((D.erase z).powerset.image (insert z)) (D.erase z).powerset := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha1
    rw [Finset.mem_powerset] at ha2
    exact (Finset.notMem_erase z D) (ha2 (Finset.mem_insert_self z b))
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ a ∈ (D.erase z).powerset.image (insert z),
      (if z ∈ a then p ^ (a.card - 1) * (1 - p) ^ (D.card - a.card)
       else -(p ^ a.card * (1 - p) ^ (D.card - 1 - a.card))) * f a =
      ∑ b ∈ (D.erase z).powerset,
        (p ^ b.card * (1 - p) ^ ((D.erase z) \ b).card) * f (insert z b) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl; intro b hb
      rw [Finset.mem_powerset] at hb
      have hzb : z ∉ b := fun h ↦ (Finset.notMem_erase z D) (hb h)
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.card_insert_of_notMem hzb,
        Nat.add_sub_cancel]
      have hcard : D.card - (b.card + 1) = ((D.erase z) \ b).card := by
        rw [Finset.card_sdiff_of_subset hb, Finset.card_erase_of_mem hz]; omega
      rw [hcard]
    · intro b₁ hb₁ b₂ hb₂ h
      have hb1 : b₁ ⊆ D.erase z := Finset.mem_powerset.mp (Finset.mem_coe.mp hb₁)
      have hb2 : b₂ ⊆ D.erase z := Finset.mem_powerset.mp (Finset.mem_coe.mp hb₂)
      have h1 : z ∉ b₁ := fun h ↦ (Finset.notMem_erase z D) (hb1 h)
      have h2 : z ∉ b₂ := fun h ↦ (Finset.notMem_erase z D) (hb2 h)
      have := congrArg (fun s ↦ s.erase z) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  have h2 : ∑ a ∈ (D.erase z).powerset,
      (if z ∈ a then p ^ (a.card - 1) * (1 - p) ^ (D.card - a.card)
       else -(p ^ a.card * (1 - p) ^ (D.card - 1 - a.card))) * f a =
      -(∑ b ∈ (D.erase z).powerset,
        (p ^ b.card * (1 - p) ^ ((D.erase z) \ b).card) * f b) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b hb
    rw [Finset.mem_powerset] at hb
    have hzb : z ∉ b := fun h ↦ (Finset.notMem_erase z D) (hb h)
    simp only [hzb, ↓reduceIte]
    have hcard : D.card - 1 - b.card = ((D.erase z) \ b).card := by
      rw [Finset.card_sdiff_of_subset hb, Finset.card_erase_of_mem hz]
    rw [hcard]; ring
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _; ring

theorem coordDeriv_gTile_checker {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (a : Finset (TileSite 3 4)) (q : TileSwitch 3 4) :
    coordDeriv (Finset.univ : Finset (TileSwitch 3 4)) q s (fun b ↦ gTile n 3 4 p s a b) =
      if q ∈ checkerSet a then
        coordDeriv (checkerSet a) q s (fun b ↦ gTile n 3 4 p s a b)
      else 0 := by
  by_cases hq : q ∈ checkerSet a
  · simp only [hq, ↓reduceIte]
    unfold coordDeriv
    have hsub : (checkerSet a).erase q ⊆ (Finset.univ : Finset (TileSwitch 3 4)).erase q :=
      Finset.erase_subset_erase q (Finset.subset_univ _)
    exact prodMean_marginalize hsub s (fun b hb ↦ by
      have h1 : (insert q b) ∩ checkerSet a = insert q (b ∩ (checkerSet a).erase q) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        by_cases hxq : x = q
        · subst hxq; simp [hq]
        · simp [hxq]
      have h2 : b ∩ checkerSet a = b ∩ (checkerSet a).erase q := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        have hqb : q ∉ b := fun h ↦ (Finset.notMem_erase q _) (hb h)
        by_cases hxq : x = q
        · subst hxq; simp [hqb]
        · simp [hxq]
      dsimp only
      rw [gTile_filter_checker (by omega) hp0 hp1 hs0 hs1 a (insert q b),
          gTile_filter_checker (by omega) hp0 hp1 hs0 hs1 a (insert q (b ∩ (checkerSet a).erase q)),
          gTile_filter_checker (by omega) hp0 hp1 hs0 hs1 a b,
          gTile_filter_checker (by omega) hp0 hp1 hs0 hs1 a (b ∩ (checkerSet a).erase q),
          h1, h2]
      have h3 : insert q (b ∩ (checkerSet a).erase q) ∩ checkerSet a =
          insert q (b ∩ (checkerSet a).erase q) := by
        rw [Finset.inter_eq_left]
        exact Finset.insert_subset hq (Finset.inter_subset_right.trans (Finset.erase_subset _ _))
      have h4 : (b ∩ (checkerSet a).erase q) ∩ checkerSet a = b ∩ (checkerSet a).erase q := by
        rw [Finset.inter_eq_left]
        exact Finset.inter_subset_right.trans (Finset.erase_subset _ _)
      rw [h3, h4])
  · simp only [hq, ↓reduceIte]
    unfold coordDeriv prodMean
    apply Finset.sum_eq_zero; intro b _
    have hnc : ¬ isChecker a q := by simpa [checkerSet] using hq
    dsimp only
    rw [gTile_insert_nonchecker (by omega) hp0 hp1 hs0 hs1 a b q hnc, sub_self, mul_zero]

/-! ### 3. Pure-`ℤ` unnormalized Bernstein polynomial arithmetic -/

/-- Direct `ℤ` unnormalized Bernstein evaluator using `Finset.range`. -/
def evalUZ (c : List ℤ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range c.length, (c.getD i 0 : ℝ) * t ^ i * (1 - t) ^ (c.length - 1 - i)

def addListsZ : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addListsZ xs ys

def convUZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, b =>
    match convUZ xs b with
    | [] => b.map (x * ·)
    | tail => addListsZ (b.map (x * ·)) (0 :: tail)

def powUZ (a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => convUZ a (powUZ a n)

theorem addListsZ_length (a b : List ℤ) : (addListsZ a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addListsZ]
  | cons x xs ih =>
    cases b with
    | nil => simp [addListsZ]
    | cons y ys => simp [addListsZ, ih ys, Nat.succ_max_succ]

theorem addListsZ_getD (a b : List ℤ) (i : ℕ) :
    (addListsZ a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [addListsZ]
  | cons x xs ih =>
    cases b with
    | nil => simp [addListsZ]
    | cons y ys =>
      cases i with
      | zero => simp [addListsZ]
      | succ j => simp only [addListsZ, List.getD_cons_succ]; exact ih ys j

theorem evalUZ_addListsZ {a b : List ℤ} (hab : a.length = b.length) (t : ℝ) :
    evalUZ (addListsZ a b) t = evalUZ a t + evalUZ b t := by
  unfold evalUZ
  have hlen : (addListsZ a b).length = a.length := by rw [addListsZ_length, hab, max_self]
  rw [hlen, hab, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [addListsZ_getD, Int.cast_add]; ring

theorem evalUZ_zero_cons (b : List ℤ) (hb : b ≠ []) (t : ℝ) :
    evalUZ (0 :: b) t = t * evalUZ b t := by
  unfold evalUZ
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.getD_cons_zero, Int.cast_zero, zero_mul, add_zero, List.getD_cons_succ,
    Nat.add_sub_cancel]
  apply Finset.sum_congr rfl; intro i _
  have hpos : 0 < b.length := List.length_pos_of_ne_nil hb
  have hsub : b.length - (i + 1) = b.length - 1 - i := by omega
  rw [hsub, pow_succ]; ring

theorem evalUZ_snoc_zero (a : List ℤ) (ha : a ≠ []) (t : ℝ) :
    evalUZ (a ++ [0]) t = (1 - t) * evalUZ a t := by
  unfold evalUZ
  have hlen : (a ++ [0]).length = a.length + 1 := by simp
  rw [hlen, Finset.sum_range_succ, Finset.mul_sum]
  have hlast : (a ++ [0]).getD a.length 0 = 0 := by simp [List.getD_eq_getElem?_getD]
  rw [hlast]; simp only [Int.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i < a.length := Finset.mem_range.mp hi
  have hget : (a ++ [0]).getD i 0 = a.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  rw [hget]
  have hpos : 0 < a.length := List.length_pos_of_ne_nil ha
  have hsub : a.length - i = (a.length - 1 - i) + 1 := by omega
  rw [hsub, pow_succ]; ring

theorem evalUZ_map_mul (x : ℤ) (b : List ℤ) (t : ℝ) :
    evalUZ (b.map (x * ·)) t = (x : ℝ) * evalUZ b t := by
  unfold evalUZ
  rw [List.length_map, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i < b.length := Finset.mem_range.mp hi
  have hget : (b.map (x * ·)).getD i 0 = x * b.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
  rw [hget, Int.cast_mul]; ring

theorem convUZ_length {a b : List ℤ} (ha : a ≠ []) (hb : b ≠ []) :
    (convUZ a b).length = a.length + b.length - 1 := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x xs ih =>
    cases xs with
    | nil => simp [convUZ]
    | cons x' xs' =>
      have hne : (x' :: xs') ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne
      cases ht : convUZ (x' :: xs') b with
      | nil =>
        rw [ht] at hih; simp at hih
        have : 0 < b.length := List.length_pos_of_ne_nil hb
        omega
      | cons y ys =>
        have hconv : convUZ (x :: x' :: xs') b = addListsZ (b.map (x * ·)) (0 :: y :: ys) := by
          unfold convUZ; rw [ht]
        rw [hconv, addListsZ_length, List.length_map, List.length_cons]
        rw [ht] at hih
        simp only [List.length_cons] at hih ⊢
        omega

theorem convUZ_ne_nil {a b : List ℤ} (ha : a ≠ []) (hb : b ≠ []) : convUZ a b ≠ [] := by
  intro h
  have hlen := convUZ_length ha hb
  rw [h] at hlen; simp at hlen
  have ha0 : 0 < a.length := List.length_pos_of_ne_nil ha
  have hb0 : 0 < b.length := List.length_pos_of_ne_nil hb
  omega

theorem evalUZ_convUZ {a b : List ℤ} (ha : a ≠ []) (hb : b ≠ []) (t : ℝ) :
    evalUZ (convUZ a b) t = evalUZ a t * evalUZ b t := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [convUZ]
      rw [evalUZ_map_mul]
      unfold evalUZ; simp
    | cons x' xs' =>
      have hne : (x' :: xs') ≠ [] := List.cons_ne_nil _ _
      have hct := convUZ_ne_nil hne hb
      have hcl := convUZ_length hne hb
      cases ht : convUZ (x' :: xs') b with
      | nil => exact absurd ht hct
      | cons y ys =>
        have hconv : convUZ (x :: x' :: xs') b = addListsZ (b.map (x * ·)) (0 :: y :: ys) := by
          unfold convUZ; rw [ht]
        rw [hconv]
        have hadd_right : ∀ (u v : List ℤ) (k : ℕ), u.length + k = v.length →
            addListsZ u v = addListsZ (u ++ List.replicate k 0) v := by
          intro u
          induction u with
          | nil =>
            intro v k hk
            simp only [List.length_nil, zero_add] at hk
            simp only [addListsZ, List.nil_append]
            induction k generalizing v with
            | zero =>
              cases v with
              | nil => rfl
              | cons _ _ => simp at hk
            | succ k ihk =>
              cases v with
              | nil => simp at hk
              | cons z zs =>
                simp only [List.replicate_succ, addListsZ, zero_add]
                congr 1; exact ihk zs (by simpa using hk)
          | cons u0 us ihu =>
            intro v k hk
            cases v with
            | nil => simp at hk
            | cons v0 vs =>
              simp only [List.cons_append, addListsZ]
              congr 1
              exact ihu vs k (by simp at hk; omega)
        have hlen_tail : (y :: ys).length = (x' :: xs').length + b.length - 1 := by rw [← ht, hcl]
        have hpad_k : (b.map (x * ·)).length + (x' :: xs').length = (0 :: y :: ys).length := by
          simp only [List.length_map, List.length_cons, hlen_tail]
          have : 0 < b.length := List.length_pos_of_ne_nil hb
          omega
        rw [hadd_right _ _ (x' :: xs').length hpad_k]
        rw [evalUZ_addListsZ (by simp only [List.length_append, List.length_replicate, hpad_k])]
        rw [evalUZ_zero_cons _ (List.cons_ne_nil _ _), ← ht, ih hne]
        have hrep : ∀ (u : List ℤ) (hu : u ≠ []) (k : ℕ),
            evalUZ (u ++ List.replicate k 0) t = (1 - t) ^ k * evalUZ u t := by
          intro u hu k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.replicate_succ', ← List.append_assoc, evalUZ_snoc_zero _ (by simp [hu]),
                ihk, pow_succ]; ring
        rw [hrep _ (by simpa) _, evalUZ_map_mul]
        have hcons : evalUZ (x :: x' :: xs') t =
            (x : ℝ) * (1 - t) ^ (x' :: xs').length + t * evalUZ (x' :: xs') t := by
          unfold evalUZ
          rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
          simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one,
            Nat.sub_zero, Nat.add_sub_cancel]
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl; intro i _
          have hsub : (x' :: xs').length - (i + 1) = (x' :: xs').length - 1 - i := by
            simp
          rw [hsub, pow_succ]; ring
        rw [hcons]; ring

theorem powUZ_ne_nil {a : List ℤ} (ha : a ≠ []) : ∀ n, powUZ a n ≠ []
  | 0 => List.cons_ne_nil _ _
  | n + 1 => convUZ_ne_nil ha (powUZ_ne_nil ha n)

theorem powUZ_length {a : List ℤ} (ha : a ≠ []) :
    ∀ n, (powUZ a n).length = n * (a.length - 1) + 1
  | 0 => by simp [powUZ]
  | n + 1 => by
    simp only [powUZ]
    rw [convUZ_length ha (powUZ_ne_nil ha n), powUZ_length ha n]
    have ha0 : 0 < a.length := List.length_pos_of_ne_nil ha
    rw [Nat.add_mul, one_mul]; omega

theorem evalUZ_powUZ {a : List ℤ} (ha : a ≠ []) (n : ℕ) (t : ℝ) :
    evalUZ (powUZ a n) t = (evalUZ a t) ^ n := by
  induction n with
  | zero => unfold powUZ evalUZ; simp
  | succ n ih =>
    simp only [powUZ]
    rw [evalUZ_convUZ ha (powUZ_ne_nil ha n), ih, pow_succ']

theorem evalUZ_pair (a b : ℤ) (t : ℝ) :
    evalUZ [a, b] t = (1 - t) * (a : ℝ) + t * (b : ℝ) := by
  unfold evalUZ
  simp [Finset.sum_range_succ]; ring

/-- Degree-17 integer unnormalized Bernstein basis polynomial for `(ap, bp, as_, bs, pad)`
satisfying `ap + bp + as_ + bs + pad = 17`. -/
def basisPoly17 (p0 p1 P s0 s1 S : ℤ) (ap bp as_ bs pad : ℕ) : List ℤ :=
  convUZ (convUZ (powUZ [p0, p1] ap) (powUZ [P - p0, P - p1] bp))
         (convUZ (convUZ (powUZ [s0, s1] as_) (powUZ [S - s0, S - s1] bs))
                 (powUZ [S, S] pad))

theorem basisPoly17_length (p0 p1 P s0 s1 S : ℤ) (ap bp as_ bs pad : ℕ)
    (hdeg : ap + bp + as_ + bs + pad = 17) :
    (basisPoly17 p0 p1 P s0 s1 S ap bp as_ bs pad).length = 18 := by
  unfold basisPoly17
  have hne : ∀ (x y : ℤ) (k : ℕ), powUZ [x, y] k ≠ [] := fun _ _ k ↦ powUZ_ne_nil (by simp) k
  rw [convUZ_length (convUZ_ne_nil (hne _ _ _) (hne _ _ _))
                    (convUZ_ne_nil (convUZ_ne_nil (hne _ _ _) (hne _ _ _)) (hne _ _ _)),
      convUZ_length (hne _ _ _) (hne _ _ _),
      convUZ_length (convUZ_ne_nil (hne _ _ _) (hne _ _ _)) (hne _ _ _),
      convUZ_length (hne _ _ _) (hne _ _ _)]
  simp only [powUZ_length (by simp : ([_, _] : List ℤ) ≠ []), List.length_cons, List.length_nil]
  omega

theorem evalUZ_basisPoly17 (p0 p1 P s0 s1 S : ℤ) (hP : (P : ℝ) ≠ 0) (hS : (S : ℝ) ≠ 0)
    (ap bp as_ bs pad : ℕ) (t : ℝ) :
    let pt := ((1 - t) * (p0 : ℝ) + t * (p1 : ℝ)) / (P : ℝ)
    let st := ((1 - t) * (s0 : ℝ) + t * (s1 : ℝ)) / (S : ℝ)
    evalUZ (basisPoly17 p0 p1 P s0 s1 S ap bp as_ bs pad) t =
      (P : ℝ) ^ (ap + bp) * (S : ℝ) ^ (as_ + bs + pad) *
        (pt ^ ap * (1 - pt) ^ bp * st ^ as_ * (1 - st) ^ bs) := by
  intro pt st
  unfold basisPoly17
  have hne : ∀ (x y : ℤ) (k : ℕ), powUZ [x, y] k ≠ [] := fun _ _ k ↦ powUZ_ne_nil (by simp) k
  rw [evalUZ_convUZ (convUZ_ne_nil (hne _ _ _) (hne _ _ _))
                    (convUZ_ne_nil (convUZ_ne_nil (hne _ _ _) (hne _ _ _)) (hne _ _ _)),
      evalUZ_convUZ (hne _ _ _) (hne _ _ _),
      evalUZ_convUZ (convUZ_ne_nil (hne _ _ _) (hne _ _ _)) (hne _ _ _),
      evalUZ_convUZ (hne _ _ _) (hne _ _ _),
      evalUZ_powUZ (by simp), evalUZ_powUZ (by simp), evalUZ_powUZ (by simp),
      evalUZ_powUZ (by simp), evalUZ_powUZ (by simp),
      evalUZ_pair, evalUZ_pair, evalUZ_pair, evalUZ_pair, evalUZ_pair]
  have hp1 : (1 - t) * (p0 : ℝ) + t * (p1 : ℝ) = (P : ℝ) * pt := by
    dsimp only [pt]; field_simp [hP]
  have hp2 : (1 - t) * ((P - p0 : ℤ) : ℝ) + t * ((P - p1 : ℤ) : ℝ) = (P : ℝ) * (1 - pt) := by
    dsimp only [pt]; push_cast; field_simp [hP]; ring
  have hs1 : (1 - t) * (s0 : ℝ) + t * (s1 : ℝ) = (S : ℝ) * st := by
    dsimp only [st]; field_simp [hS]
  have hs2 : (1 - t) * ((S - s0 : ℤ) : ℝ) + t * ((S - s1 : ℤ) : ℝ) = (S : ℝ) * (1 - st) := by
    dsimp only [st]; push_cast; field_simp [hS]; ring
  have hs3 : (1 - t) * (S : ℝ) + t * (S : ℝ) = (S : ℝ) := by ring
  rw [hp1, hp2, hs1, hs2, hs3, mul_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]
  ring

/-! ### 4. Orbit weights, `BucketCounts`, and `BinTrie` -/

structure BucketCounts where
  vin0  : ℕ := 0
  vin1  : ℕ := 0
  vin2  : ℕ := 0
  vin3  : ℕ := 0
  vout0 : ℕ := 0
  vout1 : ℕ := 0
  vout2 : ℕ := 0
  vout3 : ℕ := 0
  win0  : ℕ := 0
  win1  : ℕ := 0
  wout0 : ℕ := 0
  wout1 : ℕ := 0
  deriving DecidableEq, Repr

def BucketCounts.add (a b : BucketCounts) : BucketCounts :=
  { vin0 := a.vin0 + b.vin0, vin1 := a.vin1 + b.vin1, vin2 := a.vin2 + b.vin2, vin3 := a.vin3 + b.vin3,
    vout0 := a.vout0 + b.vout0, vout1 := a.vout1 + b.vout1, vout2 := a.vout2 + b.vout2, vout3 := a.vout3 + b.vout3,
    win0 := a.win0 + b.win0, win1 := a.win1 + b.win1, wout0 := a.wout0 + b.wout0, wout1 := a.wout1 + b.wout1 }

def BucketCounts.zero : BucketCounts := {}

def pop12 (m : ℕ) : ℕ :=
  (if testBitN m 0 then 1 else 0) + (if testBitN m 1 then 1 else 0) +
  (if testBitN m 2 then 1 else 0) + (if testBitN m 3 then 1 else 0) +
  (if testBitN m 4 then 1 else 0) + (if testBitN m 5 then 1 else 0) +
  (if testBitN m 6 then 1 else 0) + (if testBitN m 7 then 1 else 0) +
  (if testBitN m 8 then 1 else 0) + (if testBitN m 9 then 1 else 0) +
  (if testBitN m 10 then 1 else 0) + (if testBitN m 11 then 1 else 0)

def pop6 (m : ℕ) : ℕ :=
  (if testBitN m 0 then 1 else 0) + (if testBitN m 1 then 1 else 0) +
  (if testBitN m 2 then 1 else 0) + (if testBitN m 3 then 1 else 0) +
  (if testBitN m 4 then 1 else 0) + (if testBitN m 5 then 1 else 0)

theorem pop12_eq_card (ma : ℕ) : pop12 ma = (maskToSites34 ma).card := by
  rw [maskToSites34, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, idxV34, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.reduceMul, Nat.reduceAdd, pop12, testBitN_eq_testBit]
  omega

theorem pop6_eq_card (mb : ℕ) : pop6 mb = (maskToSwitches34 mb).card := by
  rw [maskToSwitches34, Finset.card_filter, Fintype.sum_prod_type]
  change pop6 mb = ∑ x : Fin 2, ∑ y : Fin 3, if testBitN mb (idxQ34 (x, y)) = true then 1 else 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, idxQ34, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.reduceMul, Nat.reduceAdd, pop6, testBitN_eq_testBit]
  omega

def pairCounts (ma mb : ℕ) : BucketCounts :=
  let cm := checkerMask34 ma
  let bit := fun m k ↦ if testBitN m k then 1 else 0
  let nbit := fun m k ↦ if testBitN m k then 0 else 1
  let vin0 := bit ma 0 + bit ma 2 + bit ma 9 + bit ma 11
  let vin1 := bit ma 3 + bit ma 5 + bit ma 6 + bit ma 8
  let vin2 := bit ma 1 + bit ma 10
  let vin3 := bit ma 4 + bit ma 7
  let win0 := (if testBitN cm 0 then bit mb 0 else 0) + (if testBitN cm 1 then bit mb 1 else 0) +
              (if testBitN cm 4 then bit mb 4 else 0) + (if testBitN cm 5 then bit mb 5 else 0)
  let win1 := (if testBitN cm 2 then bit mb 2 else 0) + (if testBitN cm 3 then bit mb 3 else 0)
  let wout0 := (if testBitN cm 0 then nbit mb 0 else 0) + (if testBitN cm 1 then nbit mb 1 else 0) +
               (if testBitN cm 4 then nbit mb 4 else 0) + (if testBitN cm 5 then nbit mb 5 else 0)
  let wout1 := (if testBitN cm 2 then nbit mb 2 else 0) + (if testBitN cm 3 then nbit mb 3 else 0)
  { vin0 := vin0, vin1 := vin1, vin2 := vin2, vin3 := vin3,
    vout0 := 4 - vin0, vout1 := 4 - vin1, vout2 := 2 - vin2, vout3 := 2 - vin3,
    win0 := win0, win1 := win1, wout0 := wout0, wout1 := wout1 }

/-- Generic fixed-depth binary trie for fast pure-kernel `O(d)` lookup/update. -/
inductive BinTrie (α : Type*) : ℕ → Type _
  | leaf (v : α) : BinTrie α 0
  | node {d : ℕ} (l r : BinTrie α d) : BinTrie α (d + 1)

def BinTrie.const {α : Type*} (v : α) : (d : ℕ) → BinTrie α d
  | 0 => .leaf v
  | d + 1 => .node (BinTrie.const v d) (BinTrie.const v d)

def BinTrie.get {α : Type*} : {d : ℕ} → BinTrie α d → ℕ → α
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

def BinTrie.set {α : Type*} : {d : ℕ} → BinTrie α d → ℕ → α → BinTrie α d
  | 0, .leaf _, _, v => .leaf v
  | _ + 1, .node l r, i, v =>
    if i % 2 = 0 then .node (l.set (i / 2) v) r else .node l (r.set (i / 2) v)

def BinTrie.modify {α : Type*} : {d : ℕ} → BinTrie α d → ℕ → (α → α) → BinTrie α d
  | 0, .leaf x, _, f => .leaf (f x)
  | _ + 1, .node l r, i, f =>
    if i % 2 = 0 then .node (l.modify (i / 2) f) r else .node l (r.modify (i / 2) f)

theorem BinTrie.get_const {α : Type*} (v : α) : ∀ (d i : ℕ), (BinTrie.const v d).get i = v
  | 0, _ => rfl
  | d + 1, i => by simp only [BinTrie.const, BinTrie.get]; split_ifs <;> exact get_const v d _

theorem BinTrie.get_set {α : Type*} : ∀ {d : ℕ} (t : BinTrie α d) (i j : ℕ) (v : α),
    i < 2 ^ d → j < 2 ^ d → (t.set i v).get j = if i = j then v else t.get j
  | 0, .leaf _, i, j, v, hi, hj => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  | d + 1, .node l r, i, j, v, hi, hj => by
    simp only [BinTrie.set, BinTrie.get]
    have hi' : i / 2 < 2 ^ d := by omega
    have hj' : j / 2 < 2 ^ d := by omega
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0
    · simp only [h1, h2, ↓reduceIte, BinTrie.get, BinTrie.get_set l _ _ v hi' hj']
      have : i = j ↔ i / 2 = j / 2 := by omega
      simp [this]
    · simp only [h1, h2, ↓reduceIte, BinTrie.get]
      have : i ≠ j := by omega
      simp [this]
    · simp only [h1, h2, ↓reduceIte, BinTrie.get]
      have : i ≠ j := by omega
      simp [this]
    · simp only [h1, h2, ↓reduceIte, BinTrie.get, BinTrie.get_set r _ _ v hi' hj']
      have : i = j ↔ i / 2 = j / 2 := by omega
      simp [this]

theorem BinTrie.get_modify {α : Type*} : ∀ {d : ℕ} (t : BinTrie α d) (i j : ℕ) (f : α → α),
    i < 2 ^ d → j < 2 ^ d → (t.modify i f).get j = if i = j then f (t.get j) else t.get j
  | 0, .leaf x, i, j, f, hi, hj => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  | d + 1, .node l r, i, j, f, hi, hj => by
    simp only [BinTrie.modify, BinTrie.get]
    have hi' : i / 2 < 2 ^ d := by omega
    have hj' : j / 2 < 2 ^ d := by omega
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0
    · simp only [h1, h2, ↓reduceIte, BinTrie.get, BinTrie.get_modify l _ _ f hi' hj']
      have : i = j ↔ i / 2 = j / 2 := by omega
      simp [this]
    · simp only [h1, h2, ↓reduceIte, BinTrie.get]
      have : i ≠ j := by omega
      simp [this]
    · simp only [h1, h2, ↓reduceIte, BinTrie.get]
      have : i ≠ j := by omega
      simp [this]
    · simp only [h1, h2, ↓reduceIte, BinTrie.get, BinTrie.get_modify r _ _ f hi' hj']
      have : i = j ↔ i / 2 = j / 2 := by omega
      simp [this]

def BinTrie.ofList {α : Type*} (default : α) (d : ℕ) (l : List α) : BinTrie α d :=
  (l.foldl (fun st x ↦ (st.1 + 1, st.2.set st.1 x)) (0, BinTrie.const default d)).2

/-! ### 5. Exact bucket-based degree-17 derivative polynomial -/

structure AggBucket where
  c  : ℕ
  na : ℕ
  nb : ℕ
  kc : ℕ
  cnt : BucketCounts
  deriving DecidableEq, Repr

structure IntervalWeights where
  p0 : ℕ
  p1 : ℕ
  P  : ℕ
  s0 : ℕ
  s1 : ℕ
  S  : ℕ
  u0 : ℕ
  u1 : ℕ
  u2 : ℕ
  u3 : ℕ
  w0 : ℕ
  w1 : ℕ
  deriving DecidableEq, Repr

def addScaledZ (cond : Bool) (acc : List ℤ) (coef : ℤ) (poly : List ℤ) : List ℤ :=
  if cond && (coef != 0) then List.zipWith (fun a b ↦ a + coef * b) acc poly else acc

theorem addScaledZ_length (cond : Bool) (acc poly : List ℤ) (coef : ℤ)
    (ha : acc.length = 18) (hp : cond = true → poly.length = 18) :
    (addScaledZ cond acc coef poly).length = 18 := by
  unfold addScaledZ
  cases cond <;> simp [ha, hp]
  split_ifs <;> simp [ha, hp]

theorem evalUZ_addScaledZ (cond : Bool) (acc poly : List ℤ) (coef : ℤ)
    (ha : acc.length = 18) (hp : cond = true → poly.length = 18) (t : ℝ) :
    evalUZ (addScaledZ cond acc coef poly) t =
      evalUZ acc t + if cond = true then (coef : ℝ) * evalUZ poly t else 0 := by
  unfold addScaledZ
  cases cond
  · simp
  · simp only [Bool.true_and, ↓reduceIte]
    by_cases hc : coef = 0
    · simp [hc]
    · have hne : (coef != 0) = true := by simp [hc]
      simp only [hne, ↓reduceIte]
      have hpl : poly.length = 18 := hp rfl
      have hlen : (List.zipWith (fun a b ↦ a + coef * b) acc poly).length = 18 := by simp [ha, hpl]
      unfold evalUZ
      rw [hlen, ha, hpl, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hi18 : i < 18 := Finset.mem_range.mp hi
      have hget : (List.zipWith (fun a b ↦ a + coef * b) acc poly).getD i 0 =
          acc.getD i 0 + coef * poly.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hlen]; exact hi18),
            List.getElem?_eq_getElem (by rw [ha]; exact hi18),
            List.getElem?_eq_getElem (by rw [hpl]; exact hi18)]
        simp [List.getElem_zipWith]
      rw [hget, Int.cast_add, Int.cast_mul]; ring

def bucketPoly17 (iw : IntervalWeights) (na nb kc : ℕ) (cnt : BucketCounts) : List ℤ :=
  let dp : ℤ := (iw.p1 : ℤ) - (iw.p0 : ℤ)
  let ds : ℤ := (iw.s0 : ℤ) - (iw.s1 : ℤ)
  let uIn  : ℤ := (iw.u0 * cnt.vin0 + iw.u1 * cnt.vin1 + iw.u2 * cnt.vin2 + iw.u3 * cnt.vin3 : ℕ)
  let uOut : ℤ := (iw.u0 * cnt.vout0 + iw.u1 * cnt.vout1 + iw.u2 * cnt.vout2 + iw.u3 * cnt.vout3 : ℕ)
  let wIn  : ℤ := (iw.w0 * cnt.win0 + iw.w1 * cnt.win1 : ℕ)
  let wOut : ℤ := (iw.w0 * cnt.wout0 + iw.w1 * cnt.wout1 : ℕ)
  let a0 := List.replicate 18 (0 : ℤ)
  let a1 := addScaledZ (decide (1 ≤ na)) a0 (-(dp * uIn))
    (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S (na - 1) (12 - na) nb (kc - nb) (6 - kc))
  let a2 := addScaledZ (decide (na ≤ 11)) a1 (dp * uOut)
    (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S na (11 - na) nb (kc - nb) (6 - kc))
  let a3 := addScaledZ (decide (1 ≤ nb)) a2 (ds * wIn)
    (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S na (12 - na) (nb - 1) (kc - nb) (6 - kc))
  addScaledZ (decide (nb < kc)) a3 (-(ds * wOut))
    (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S na (12 - na) nb (kc - 1 - nb) (6 - kc))

theorem bucketPoly17_length (iw : IntervalWeights) (na nb kc : ℕ) (cnt : BucketCounts)
    (hna : na ≤ 12) (hnb : nb ≤ kc) (hkc : kc ≤ 6) :
    (bucketPoly17 iw na nb kc cnt).length = 18 := by
  unfold bucketPoly17
  dsimp only
  apply addScaledZ_length
  · apply addScaledZ_length
    · apply addScaledZ_length
      · apply addScaledZ_length
        · simp
        · intro h; exact basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
      · intro h; exact basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
    · intro h; exact basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  · intro h; exact basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)

theorem evalUZ_bucketPoly17 (iw : IntervalWeights)
    (hP : (iw.P : ℝ) ≠ 0) (hS : (iw.S : ℝ) ≠ 0)
    (na nb kc : ℕ) (cnt : BucketCounts) (hna : na ≤ 12) (hnb : nb ≤ kc) (hkc : kc ≤ 6) (t : ℝ) :
    let pt := ((1 - t) * (iw.p0 : ℝ) + t * (iw.p1 : ℝ)) / (iw.P : ℝ)
    let st := ((1 - t) * (iw.s0 : ℝ) + t * (iw.s1 : ℝ)) / (iw.S : ℝ)
    let dp : ℝ := (iw.p1 : ℝ) - (iw.p0 : ℝ)
    let ds : ℝ := (iw.s0 : ℝ) - (iw.s1 : ℝ)
    let uIn  : ℝ := (iw.u0 * cnt.vin0 + iw.u1 * cnt.vin1 + iw.u2 * cnt.vin2 + iw.u3 * cnt.vin3 : ℕ)
    let uOut : ℝ := (iw.u0 * cnt.vout0 + iw.u1 * cnt.vout1 + iw.u2 * cnt.vout2 + iw.u3 * cnt.vout3 : ℕ)
    let wIn  : ℝ := (iw.w0 * cnt.win0 + iw.w1 * cnt.win1 : ℕ)
    let wOut : ℝ := (iw.w0 * cnt.wout0 + iw.w1 * cnt.wout1 : ℕ)
    evalUZ (bucketPoly17 iw na nb kc cnt) t =
      (iw.P : ℝ) ^ 11 * (iw.S : ℝ) ^ 6 * (-(dp * uIn)) *
        (if 1 ≤ na then pt ^ (na - 1) * (1 - pt) ^ (12 - na) * st ^ nb * (1 - st) ^ (kc - nb) else 0) +
      (iw.P : ℝ) ^ 11 * (iw.S : ℝ) ^ 6 * (dp * uOut) *
        (if na ≤ 11 then pt ^ na * (1 - pt) ^ (11 - na) * st ^ nb * (1 - st) ^ (kc - nb) else 0) +
      (iw.P : ℝ) ^ 12 * (iw.S : ℝ) ^ 5 * (ds * wIn) *
        (if 1 ≤ nb then pt ^ na * (1 - pt) ^ (12 - na) * st ^ (nb - 1) * (1 - st) ^ (kc - nb) else 0) +
      (iw.P : ℝ) ^ 12 * (iw.S : ℝ) ^ 5 * (-(ds * wOut)) *
        (if nb < kc then pt ^ na * (1 - pt) ^ (12 - na) * st ^ nb * (1 - st) ^ (kc - 1 - nb) else 0) := by
  intro pt st dp ds uIn uOut wIn wOut
  unfold bucketPoly17
  dsimp only
  have hb1 : decide (1 ≤ na) = true → (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S (na - 1) (12 - na) nb (kc - nb) (6 - kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have hb2 : decide (na ≤ 11) = true → (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S na (11 - na) nb (kc - nb) (6 - kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have hb3 : decide (1 ≤ nb) = true → (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S na (12 - na) (nb - 1) (kc - nb) (6 - kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have hb4 : decide (nb < kc) = true → (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S na (12 - na) nb (kc - 1 - nb) (6 - kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have h0 : (List.replicate 18 (0 : ℤ)).length = 18 := by simp
  have h1 := addScaledZ_length (decide (1 ≤ na)) (List.replicate 18 0) _
    (-(((iw.p1 : ℤ) - iw.p0) * ((iw.u0 * cnt.vin0 + iw.u1 * cnt.vin1 + iw.u2 * cnt.vin2 + iw.u3 * cnt.vin3 : ℕ) : ℤ))) h0 hb1
  have h2 := addScaledZ_length (decide (na ≤ 11)) _ _
    (((iw.p1 : ℤ) - iw.p0) * ((iw.u0 * cnt.vout0 + iw.u1 * cnt.vout1 + iw.u2 * cnt.vout2 + iw.u3 * cnt.vout3 : ℕ) : ℤ)) h1 hb2
  have h3 := addScaledZ_length (decide (1 ≤ nb)) _ _
    (((iw.s0 : ℤ) - iw.s1) * ((iw.w0 * cnt.win0 + iw.w1 * cnt.win1 : ℕ) : ℤ)) h2 hb3
  rw [evalUZ_addScaledZ _ _ _ _ h3 hb4,
      evalUZ_addScaledZ _ _ _ _ h2 hb3,
      evalUZ_addScaledZ _ _ _ _ h1 hb2,
      evalUZ_addScaledZ _ _ _ _ h0 hb1]
  have hz : evalUZ (List.replicate 18 (0 : ℤ)) t = 0 := by
    unfold evalUZ; apply Finset.sum_eq_zero; intro i hi
    have hi18 : i < 18 := by simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left_iff.mpr (fun h => absurd hi18 h)]; simp
  rw [hz, zero_add]
  have hP' : ((iw.P : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hP
  have hS' : ((iw.S : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hS
  congr 1
  · congr 1
    · congr 1
      · by_cases h : 1 ≤ na
        · simp only [h, decide_true, ↓reduceIte, evalUZ_basisPoly17 _ _ _ _ _ _ hP' hS']
          rw [show na - 1 + (12 - na) = 11 by omega, show nb + (kc - nb) + (6 - kc) = 6 by omega]
          dsimp only [pt, st, dp, uIn]; push_cast; ring
        · simp [h]
      · by_cases h : na ≤ 11
        · simp only [h, decide_true, ↓reduceIte, evalUZ_basisPoly17 _ _ _ _ _ _ hP' hS']
          rw [show na + (11 - na) = 11 by omega, show nb + (kc - nb) + (6 - kc) = 6 by omega]
          dsimp only [pt, st, dp, uOut]; push_cast; ring
        · simp [h]
    · by_cases h : 1 ≤ nb
      · simp only [h, decide_true, ↓reduceIte, evalUZ_basisPoly17 _ _ _ _ _ _ hP' hS']
        rw [show na + (12 - na) = 12 by omega, show nb - 1 + (kc - nb) + (6 - kc) = 5 by omega]
        dsimp only [pt, st, ds, wIn]; push_cast; ring
      · simp [h]
  · by_cases h : nb < kc
    · simp only [h, decide_true, ↓reduceIte, evalUZ_basisPoly17 _ _ _ _ _ _ hP' hS']
      rw [show na + (12 - na) = 12 by omega, show nb + (kc - 1 - nb) + (6 - kc) = 5 by omega]
      dsimp only [pt, st, ds, wOut]; push_cast; ring
    · simp [h]

theorem evalUZ_bucketPoly17_add (iw : IntervalWeights)
    (hP : (iw.P : ℝ) ≠ 0) (hS : (iw.S : ℝ) ≠ 0)
    (na nb kc : ℕ) (c1 c2 : BucketCounts) (hna : na ≤ 12) (hnb : nb ≤ kc) (hkc : kc ≤ 6) (t : ℝ) :
    evalUZ (bucketPoly17 iw na nb kc (c1.add c2)) t =
      evalUZ (bucketPoly17 iw na nb kc c1) t + evalUZ (bucketPoly17 iw na nb kc c2) t := by
  rw [evalUZ_bucketPoly17 iw hP hS na nb kc (c1.add c2) hna hnb hkc t,
      evalUZ_bucketPoly17 iw hP hS na nb kc c1 hna hnb hkc t,
      evalUZ_bucketPoly17 iw hP hS na nb kc c2 hna hnb hkc t]
  simp only [BucketCounts.add]; push_cast; ring

theorem evalUZ_bucketPoly17_zero (iw : IntervalWeights)
    (hP : (iw.P : ℝ) ≠ 0) (hS : (iw.S : ℝ) ≠ 0)
    (na nb kc : ℕ) (hna : na ≤ 12) (hnb : nb ≤ kc) (hkc : kc ≤ 6) (t : ℝ) :
    evalUZ (bucketPoly17 iw na nb kc BucketCounts.zero) t = 0 := by
  rw [evalUZ_bucketPoly17 iw hP hS na nb kc BucketCounts.zero hna hnb hkc t]
  simp [BucketCounts.zero]


/-! ### 6. End-to-end 3x4 bitmask, bucket, and flow certificate verification -/

theorem BinTrie.get_ofList_aux {α : Type*} (d : ℕ) :
    ∀ (l : List α) (k : ℕ) (tr : BinTrie α d) (i : ℕ),
      k + l.length ≤ 2 ^ d → i < 2 ^ d →
      ((l.foldl (fun st x ↦ (st.1 + 1, st.2.set st.1 x)) (k, tr)).2).get i =
        if h : k ≤ i ∧ i < k + l.length then l[i - k]'(by omega) else tr.get i
  | [], k, tr, i, _, _ => by
    simp only [List.foldl_nil, List.length_nil, add_zero]
    split_ifs with h
    · omega
    · rfl
  | x :: xs, k, tr, i, hlen, hi => by
    simp only [List.foldl_cons, List.length_cons] at hlen ⊢
    rw [BinTrie.get_ofList_aux d xs (k + 1) (tr.set k x) i (by omega) hi]
    rw [BinTrie.get_set tr k i x (by omega) hi]
    by_cases h1 : k + 1 ≤ i ∧ i < k + 1 + xs.length
    · have h2 : k ≤ i ∧ i < k + (xs.length + 1) := by omega
      rw [dif_pos h1, dif_pos h2]
      have hidx : i - k = (i - (k + 1)) + 1 := by omega
      simp [hidx]
    · by_cases hki : k = i
      · subst hki
        have h2 : k ≤ k ∧ k < k + (xs.length + 1) := by omega
        rw [dif_neg h1, dif_pos h2, if_pos rfl]
        simp
      · have h2 : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [dif_neg h1, dif_neg h2, if_neg hki]

theorem BinTrie.get_ofList {α : Type*} (default : α) (d : ℕ) (l : List α) (i : ℕ)
    (hlen : l.length ≤ 2 ^ d) (hi : i < l.length) :
    (BinTrie.ofList default d l).get i = l[i] := by
  unfold BinTrie.ofList
  rw [BinTrie.get_ofList_aux d l 0 (BinTrie.const default d) i (by simpa using hlen) (lt_of_lt_of_le hi hlen)]
  have h : 0 ≤ i ∧ i < 0 + l.length := by omega
  rw [dif_pos h]; simp

/-- Site orbit weight on the `3×4` tile. -/
def siteWeight (iw : IntervalWeights) (v : TileSite 3 4) : ℕ :=
  match idxV34 v with
  | 0 | 2 | 9 | 11 => iw.u0
  | 3 | 5 | 6 | 8  => iw.u1
  | 1 | 10         => iw.u2
  | _              => iw.u3

/-- Switch orbit weight on the `3×4` tile. -/
def switchWeight (iw : IntervalWeights) (q : TileSwitch 3 4) : ℕ :=
  match idxQ34 q with
  | 0 | 1 | 4 | 5 => iw.w0
  | _             => iw.w1

theorem sum_siteWeight (iw : IntervalWeights) :
    ∑ v : TileSite 3 4, (siteWeight iw v : ℝ) =
      ((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, siteWeight, idxV34, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.reduceMul, Nat.reduceAdd]
  push_cast; ring

theorem sum_switchWeight (iw : IntervalWeights) :
    ∑ q : TileSwitch 3 4, (switchWeight iw q : ℝ) =
      ((4 * iw.w0 + 2 * iw.w1 : ℕ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  change ∑ x : Fin 2, ∑ y : Fin 3, (switchWeight iw (x, y) : ℝ) = _
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, switchWeight, idxQ34, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceMul, Nat.reduceAdd]
  push_cast; ring

private theorem ite_nat_cast_mul (b : Bool) (c : ℕ) :
    (if b = true then (c : ℝ) else 0) = (c : ℝ) * ((if b = true then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  cases b <;> simp

private theorem ite_and_nat_cast_mul (b1 b2 : Bool) (c : ℕ) :
    (if b1 = true then (if b2 = true then (c : ℝ) else 0) else 0) =
    (c : ℝ) * ((if b1 = true then (if b2 = true then (1 : ℕ) else 0) else 0 : ℕ) : ℝ) := by
  cases b1 <;> cases b2 <;> simp

private theorem ite_and_not_nat_cast_mul (b1 b2 : Bool) (c : ℕ) :
    (if b1 = true then (if b2 = true then (0 : ℝ) else (c : ℝ)) else 0) =
    (c : ℝ) * ((if b1 = true then (if b2 = true then (0 : ℕ) else 1) else 0 : ℕ) : ℝ) := by
  cases b1 <;> cases b2 <;> simp

theorem sum_siteWeight_in (iw : IntervalWeights) (ma mb : ℕ) :
    ∑ v : TileSite 3 4, (if v ∈ maskToSites34 ma then (siteWeight iw v : ℝ) else 0) =
      ((iw.u0 * (pairCounts ma mb).vin0 + iw.u1 * (pairCounts ma mb).vin1 +
        iw.u2 * (pairCounts ma mb).vin2 + iw.u3 * (pairCounts ma mb).vin3 : ℕ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, mem_maskToSites34, siteWeight, idxV34,
    pairCounts, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, Nat.reduceMul, Nat.reduceAdd, testBitN_eq_testBit,
    ite_nat_cast_mul]
  push_cast; ring

theorem sum_siteWeight_out (iw : IntervalWeights) (ma mb : ℕ) :
    ∑ v : TileSite 3 4, (if v ∈ maskToSites34 ma then (0 : ℝ) else (siteWeight iw v : ℝ)) =
      ((iw.u0 * (pairCounts ma mb).vout0 + iw.u1 * (pairCounts ma mb).vout1 +
        iw.u2 * (pairCounts ma mb).vout2 + iw.u3 * (pairCounts ma mb).vout3 : ℕ) : ℝ) := by
  have htot := sum_siteWeight iw
  have hin := sum_siteWeight_in iw ma mb
  have hsplit : (∑ v : TileSite 3 4, (if v ∈ maskToSites34 ma then (siteWeight iw v : ℝ) else 0)) +
      (∑ v : TileSite 3 4, (if v ∈ maskToSites34 ma then (0 : ℝ) else (siteWeight iw v : ℝ))) =
      ∑ v : TileSite 3 4, (siteWeight iw v : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
  have hle0 : (pairCounts ma mb).vin0 ≤ 4 := by
    dsimp [pairCounts]; split_ifs <;> omega
  have hle1 : (pairCounts ma mb).vin1 ≤ 4 := by
    dsimp [pairCounts]; split_ifs <;> omega
  have hle2 : (pairCounts ma mb).vin2 ≤ 2 := by
    dsimp [pairCounts]; split_ifs <;> omega
  have hle3 : (pairCounts ma mb).vin3 ≤ 2 := by
    dsimp [pairCounts]; split_ifs <;> omega
  have hv0 : (pairCounts ma mb).vout0 = 4 - (pairCounts ma mb).vin0 := rfl
  have hv1 : (pairCounts ma mb).vout1 = 4 - (pairCounts ma mb).vin1 := rfl
  have hv2 : (pairCounts ma mb).vout2 = 2 - (pairCounts ma mb).vin2 := rfl
  have hv3 : (pairCounts ma mb).vout3 = 2 - (pairCounts ma mb).vin3 := rfl
  rw [hv0, hv1, hv2, hv3]
  have hrhs : ((iw.u0 * (4 - (pairCounts ma mb).vin0) + iw.u1 * (4 - (pairCounts ma mb).vin1) +
      iw.u2 * (2 - (pairCounts ma mb).vin2) + iw.u3 * (2 - (pairCounts ma mb).vin3) : ℕ) : ℝ) +
      ((iw.u0 * (pairCounts ma mb).vin0 + iw.u1 * (pairCounts ma mb).vin1 +
      iw.u2 * (pairCounts ma mb).vin2 + iw.u3 * (pairCounts ma mb).vin3 : ℕ) : ℝ) =
      ((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) := by
    norm_cast
    have h0 : iw.u0 * (4 - (pairCounts ma mb).vin0) + iw.u0 * (pairCounts ma mb).vin0 = 4 * iw.u0 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle0, mul_comm]
    have h1 : iw.u1 * (4 - (pairCounts ma mb).vin1) + iw.u1 * (pairCounts ma mb).vin1 = 4 * iw.u1 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle1, mul_comm]
    have h2 : iw.u2 * (2 - (pairCounts ma mb).vin2) + iw.u2 * (pairCounts ma mb).vin2 = 2 * iw.u2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle2, mul_comm]
    have h3 : iw.u3 * (2 - (pairCounts ma mb).vin3) + iw.u3 * (pairCounts ma mb).vin3 = 2 * iw.u3 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle3, mul_comm]
    omega
  linarith

theorem sum_switchWeight_in (iw : IntervalWeights) (ma mb : ℕ) :
    ∑ q : TileSwitch 3 4,
      (if q ∈ checkerSet (maskToSites34 ma) then
        (if q ∈ maskToSwitches34 mb then (switchWeight iw q : ℝ) else 0) else 0) =
      ((iw.w0 * (pairCounts ma mb).win0 + iw.w1 * (pairCounts ma mb).win1 : ℕ) : ℝ) := by
  have hcm := maskToSwitches34_checkerMask34 ma
  rw [← hcm]
  simp_rw [mem_maskToSwitches34]
  rw [Fintype.sum_prod_type]
  change ∑ x : Fin 2, ∑ y : Fin 3,
      (if (checkerMask34 ma).testBit (idxQ34 (x, y)) = true then
        (if mb.testBit (idxQ34 (x, y)) = true then (switchWeight iw (x, y) : ℝ) else 0) else 0) = _
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, switchWeight, idxQ34,
    pairCounts, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceMul, Nat.reduceAdd, testBitN_eq_testBit, ite_and_nat_cast_mul]
  push_cast; ring

theorem sum_switchWeight_out (iw : IntervalWeights) (ma mb : ℕ) :
    ∑ q : TileSwitch 3 4,
      (if q ∈ checkerSet (maskToSites34 ma) then
        (if q ∈ maskToSwitches34 mb then (0 : ℝ) else (switchWeight iw q : ℝ)) else 0) =
      ((iw.w0 * (pairCounts ma mb).wout0 + iw.w1 * (pairCounts ma mb).wout1 : ℕ) : ℝ) := by
  have hcm := maskToSwitches34_checkerMask34 ma
  rw [← hcm]
  simp_rw [mem_maskToSwitches34]
  rw [Fintype.sum_prod_type]
  change ∑ x : Fin 2, ∑ y : Fin 3,
      (if (checkerMask34 ma).testBit (idxQ34 (x, y)) = true then
        (if mb.testBit (idxQ34 (x, y)) = true then (0 : ℝ) else (switchWeight iw (x, y) : ℝ)) else 0) = _
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, switchWeight, idxQ34,
    pairCounts, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceMul, Nat.reduceAdd, testBitN_eq_testBit, ite_and_not_nat_cast_mul]
  push_cast; ring

/-- List of all submasks of `cm` in `0..63`. -/
def submasksOf (cm : ℕ) : List ℕ :=
  (List.range 64).filter (fun mb ↦ (mb &&& cm) == mb)

/-- Canonical deterministic enumeration of all checkerboard-active `(ma, mb)` pairs. -/
def enumActivePairs : List (ℕ × ℕ) :=
  (List.range 4096).flatMap fun ma ↦
    (submasksOf (checkerMask34 ma)).map fun mb ↦ (ma, mb)

theorem submask_iff_subset {ma mb : ℕ} (hmb : mb < 64) :
    ((mb &&& checkerMask34 ma) == mb) = true ↔
      maskToSwitches34 mb ⊆ checkerSet (maskToSites34 ma) := by
  rw [← maskToSwitches34_checkerMask34 ma, beq_iff_eq]
  constructor
  · intro h q hq
    rw [mem_maskToSwitches34] at hq ⊢
    rw [← h, Nat.testBit_and] at hq
    exact (Bool.and_eq_true _ _).mp hq |>.2
  · intro hsub
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 6
    · let q : TileSwitch 3 4 := (⟨k % 2, Nat.mod_lt _ (by omega)⟩, ⟨k / 2, by omega⟩)
      have hidx : idxQ34 q = k := by
        dsimp [idxQ34, q]; omega
      cases hb : mb.testBit k
      · simp
      · have hq : q ∈ maskToSwitches34 mb := by rw [mem_maskToSwitches34, hidx]; exact hb
        have hqc := hsub hq
        rw [mem_maskToSwitches34, hidx] at hqc
        simp [hqc]
    · have hfalse : mb.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hmb (by
        calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hfalse]

theorem sum_powerset_sites_eq_range (f : Finset (TileSite 3 4) → ℝ) :
    ∑ a ∈ (Finset.univ : Finset (TileSite 3 4)).powerset, f a =
      ∑ ma ∈ Finset.range 4096, f (maskToSites34 ma) := by
  symm
  refine Finset.sum_bij (fun ma _ ↦ maskToSites34 ma) ?_ ?_ ?_ ?_
  · intro ma _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro m1 hm1 m2 hm2 heq
    have h1 := sitesToMask34_maskToSites34 (by simpa using hm1 : m1 < 2 ^ 12)
    have h2 := sitesToMask34_maskToSites34 (by simpa using hm2 : m2 < 2 ^ 12)
    rw [← h1, ← h2, heq]
  · intro a _
    exact ⟨sitesToMask34 a, Finset.mem_range.mpr (by simpa using sitesToMask34_lt a),
      maskToSites34_sitesToMask34 a⟩
  · intro _ _; rfl

theorem sum_powerset_checker_eq_submasks (ma : ℕ) (f : Finset (TileSwitch 3 4) → ℝ) :
    ∑ b ∈ (checkerSet (maskToSites34 ma)).powerset, f b =
      ((submasksOf (checkerMask34 ma)).map (fun mb ↦ f (maskToSwitches34 mb))).sum := by
  have hnodup : (submasksOf (checkerMask34 ma)).Nodup :=
    (List.nodup_range (n := 64)).filter _
  rw [← List.sum_toFinset _ hnodup]
  symm
  refine Finset.sum_bij (fun mb _ ↦ maskToSwitches34 mb) ?_ ?_ ?_ ?_
  · intro mb hmb
    simp only [List.mem_toFinset, submasksOf, List.mem_filter, List.mem_range] at hmb
    exact Finset.mem_powerset.mpr ((submask_iff_subset hmb.1).mp hmb.2)
  · intro m1 hm1 m2 hm2 heq
    simp only [List.mem_toFinset, submasksOf, List.mem_filter, List.mem_range] at hm1 hm2
    have h1 := switchesToMask34_maskToSwitches34 (by omega : m1 < 2 ^ 6)
    have h2 := switchesToMask34_maskToSwitches34 (by omega : m2 < 2 ^ 6)
    rw [← h1, ← h2, heq]
  · intro b hb
    have hsub := Finset.mem_powerset.mp hb
    refine ⟨switchesToMask34 b, ?_, maskToSwitches34_switchesToMask34 b⟩
    simp only [List.mem_toFinset, submasksOf, List.mem_filter, List.mem_range]
    have hlt : switchesToMask34 b < 64 := by simpa using switchesToMask34_lt b
    exact ⟨hlt, (submask_iff_subset hlt).mpr (by rwa [maskToSwitches34_switchesToMask34])⟩
  · intro _ _; rfl

private theorem list_mul_sum {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun x ↦ c * f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem weighted_deriv_eq_enumActivePairs {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (iw : IntervalWeights) (hP : (iw.P : ℝ) ≠ 0) (hS : (iw.S : ℝ) ≠ 0) (t : ℝ)
    (hpt0 : 0 ≤ ((1 - t) * (iw.p0 : ℝ) + t * (iw.p1 : ℝ)) / (iw.P : ℝ))
    (hpt1 : ((1 - t) * (iw.p0 : ℝ) + t * (iw.p1 : ℝ)) / (iw.P : ℝ) ≤ 1)
    (hst0 : 0 ≤ ((1 - t) * (iw.s0 : ℝ) + t * (iw.s1 : ℝ)) / (iw.S : ℝ))
    (hst1 : ((1 - t) * (iw.s0 : ℝ) + t * (iw.s1 : ℝ)) / (iw.S : ℝ) ≤ 1) :
    let pt := ((1 - t) * (iw.p0 : ℝ) + t * (iw.p1 : ℝ)) / (iw.P : ℝ)
    let st := ((1 - t) * (iw.s0 : ℝ) + t * (iw.s1 : ℝ)) / (iw.S : ℝ)
    (iw.P : ℝ) ^ 12 * (iw.S : ℝ) ^ 5 * ((iw.s0 : ℝ) - (iw.s1 : ℝ)) *
      (∑ q : TileSwitch 3 4, (switchWeight iw q : ℝ) *
        dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (embSwitch n q) pt st (torusCycleInd n)) -
    (iw.P : ℝ) ^ 11 * (iw.S : ℝ) ^ 6 * ((iw.p1 : ℝ) - (iw.p0 : ℝ)) *
      (∑ v : TileSite 3 4, (siteWeight iw v : ℝ) *
        dSite (Finset.univ : Finset (Torus n)) Finset.univ (embSite n v) pt st (torusCycleInd n)) =
    (enumActivePairs.map fun p ↦
      evalUZ (bucketPoly17 iw (pop12 p.1) (pop6 p.2) (pop6 (checkerMask34 p.1)) (pairCounts p.1 p.2)) t *
        gTile n 3 4 pt st (maskToSites34 p.1) (maskToSwitches34 p.2)).sum := by
  intro pt st
  have hsite_sum :
      ∑ v : TileSite 3 4, (siteWeight iw v : ℝ) *
        dSite (Finset.univ : Finset (Torus n)) Finset.univ (embSite n v) pt st (torusCycleInd n) =
      ∑ ma ∈ Finset.range 4096,
        ((submasksOf (checkerMask34 ma)).map fun mb ↦
          (((iw.u0 * (pairCounts ma mb).vin0 + iw.u1 * (pairCounts ma mb).vin1 +
             iw.u2 * (pairCounts ma mb).vin2 + iw.u3 * (pairCounts ma mb).vin3 : ℕ) : ℝ) *
            (if 1 ≤ pop12 ma then pt ^ (pop12 ma - 1) * (1 - pt) ^ (12 - pop12 ma) *
              st ^ pop6 mb * (1 - st) ^ (pop6 (checkerMask34 ma) - pop6 mb) else 0) -
           ((iw.u0 * (pairCounts ma mb).vout0 + iw.u1 * (pairCounts ma mb).vout1 +
             iw.u2 * (pairCounts ma mb).vout2 + iw.u3 * (pairCounts ma mb).vout3 : ℕ) : ℝ) *
            (if pop12 ma ≤ 11 then pt ^ pop12 ma * (1 - pt) ^ (11 - pop12 ma) *
              st ^ pop6 mb * (1 - st) ^ (pop6 (checkerMask34 ma) - pop6 mb) else 0)) *
          gTile n 3 4 pt st (maskToSites34 ma) (maskToSwitches34 mb)).sum := by
    have h1 : ∀ v : TileSite 3 4,
        dSite (Finset.univ : Finset (Torus n)) Finset.univ (embSite n v) pt st (torusCycleInd n) =
        ∑ a ∈ (Finset.univ : Finset (TileSite 3 4)).powerset,
          (if v ∈ a then pt ^ (a.card - 1) * (1 - pt) ^ (12 - a.card)
           else -(pt ^ a.card * (1 - pt) ^ (11 - a.card))) *
          prodMean (checkerSet a) st (fun b ↦ gTile n 3 4 pt st a b) := by
      intro v
      rw [dSite_torusCycle_eq_tile hn v pt st, coordDeriv_eq_sum_powerset _ (Finset.mem_univ v)]
      have hcard : (Finset.univ : Finset (TileSite 3 4)).card = 12 := by simp [TileSite]
      rw [hcard]
      apply Finset.sum_congr rfl; intro a _
      exact congrArg _ (prodMean_marginalize (Finset.subset_univ _) st (fun b _ ↦
        gTile_filter_checker (by omega) hpt0 hpt1 hst0 hst1 a b))
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm, sum_powerset_sites_eq_range]
    apply Finset.sum_congr rfl; intro ma _
    have hpopA : (maskToSites34 ma).card = pop12 ma := (pop12_eq_card ma).symm
    have hpopC : (checkerSet (maskToSites34 ma)).card = pop6 (checkerMask34 ma) := by
      rw [← maskToSwitches34_checkerMask34 ma, pop6_eq_card]
    have hcoeff : ∀ mb : ℕ,
        ∑ v : TileSite 3 4, (siteWeight iw v : ℝ) *
          (if v ∈ maskToSites34 ma then pt ^ (pop12 ma - 1) * (1 - pt) ^ (12 - pop12 ma)
           else -(pt ^ pop12 ma * (1 - pt) ^ (11 - pop12 ma))) =
        ((iw.u0 * (pairCounts ma mb).vin0 + iw.u1 * (pairCounts ma mb).vin1 +
          iw.u2 * (pairCounts ma mb).vin2 + iw.u3 * (pairCounts ma mb).vin3 : ℕ) : ℝ) *
          (if 1 ≤ pop12 ma then pt ^ (pop12 ma - 1) * (1 - pt) ^ (12 - pop12 ma) else 0) -
        ((iw.u0 * (pairCounts ma mb).vout0 + iw.u1 * (pairCounts ma mb).vout1 +
          iw.u2 * (pairCounts ma mb).vout2 + iw.u3 * (pairCounts ma mb).vout3 : ℕ) : ℝ) *
          (if pop12 ma ≤ 11 then pt ^ pop12 ma * (1 - pt) ^ (11 - pop12 ma) else 0) := by
      intro mb
      have hsplit : ∑ v : TileSite 3 4, (siteWeight iw v : ℝ) *
          (if v ∈ maskToSites34 ma then pt ^ (pop12 ma - 1) * (1 - pt) ^ (12 - pop12 ma)
           else -(pt ^ pop12 ma * (1 - pt) ^ (11 - pop12 ma))) =
          (∑ v : TileSite 3 4, if v ∈ maskToSites34 ma then (siteWeight iw v : ℝ) else 0) *
            (pt ^ (pop12 ma - 1) * (1 - pt) ^ (12 - pop12 ma)) -
          (∑ v : TileSite 3 4, if v ∈ maskToSites34 ma then (0 : ℝ) else (siteWeight iw v : ℝ)) *
            (pt ^ pop12 ma * (1 - pt) ^ (11 - pop12 ma)) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
      rw [hsplit, sum_siteWeight_in iw ma mb, sum_siteWeight_out iw ma mb]
      have hvin0 : ¬ (1 ≤ pop12 ma) →
          (iw.u0 * (pairCounts ma mb).vin0 + iw.u1 * (pairCounts ma mb).vin1 +
           iw.u2 * (pairCounts ma mb).vin2 + iw.u3 * (pairCounts ma mb).vin3 : ℕ) = 0 := by
        intro h0
        have hcard0 : (maskToSites34 ma).card = 0 := by omega
        have hemp : maskToSites34 ma = ∅ := Finset.card_eq_zero.mp hcard0
        have hzero : ∑ v : TileSite 3 4, (if v ∈ maskToSites34 ma then (siteWeight iw v : ℝ) else 0) = 0 := by
          simp [hemp]
        rw [sum_siteWeight_in iw ma mb] at hzero
        exact_mod_cast hzero
      have hvout0 : ¬ (pop12 ma ≤ 11) →
          (iw.u0 * (pairCounts ma mb).vout0 + iw.u1 * (pairCounts ma mb).vout1 +
           iw.u2 * (pairCounts ma mb).vout2 + iw.u3 * (pairCounts ma mb).vout3 : ℕ) = 0 := by
        intro h12
        have hcard12 : (maskToSites34 ma).card = (Finset.univ : Finset (TileSite 3 4)).card := by
          have : (Finset.univ : Finset (TileSite 3 4)).card = 12 := by simp [TileSite]
          have : (maskToSites34 ma).card ≤ 12 := by
            rw [← this]; exact Finset.card_le_univ _
          omega
        have huniv : maskToSites34 ma = Finset.univ := Finset.eq_univ_of_card _ hcard12
        have hzero : ∑ v : TileSite 3 4, (if v ∈ maskToSites34 ma then (0 : ℝ) else (siteWeight iw v : ℝ)) = 0 := by
          simp [huniv]
        rw [sum_siteWeight_out iw ma mb] at hzero
        exact_mod_cast hzero
      by_cases ha1 : 1 ≤ pop12 ma <;> by_cases ha2 : pop12 ma ≤ 11
      · simp [ha1, ha2]
      · simp only [ha1, ha2, ↓reduceIte, mul_zero, hvout0 ha2, Nat.cast_zero, zero_mul]
      · simp only [ha1, ha2, ↓reduceIte, mul_zero, hvin0 ha1, Nat.cast_zero, zero_mul]
      · omega
    simp_rw [hpopA, ← mul_assoc, ← Finset.sum_mul]
    rw [hcoeff 0]
    unfold prodMean
    rw [sum_powerset_checker_eq_submasks ma, list_mul_sum]
    congr 1; apply List.map_congr_left; intro mb hmb
    have hmb' : mb < 64 ∧ ((mb &&& checkerMask34 ma) == mb) = true := by
      simpa [submasksOf] using hmb
    have hsub := (submask_iff_subset hmb'.1).mp hmb'.2
    have hdiff : (checkerSet (maskToSites34 ma) \ maskToSwitches34 mb).card =
        pop6 (checkerMask34 ma) - pop6 mb := by
      rw [Finset.card_sdiff_of_subset hsub, hpopC, ← pop6_eq_card]
    have hpc : pairCounts ma mb =
        { (pairCounts ma 0) with
          win0 := (pairCounts ma mb).win0, win1 := (pairCounts ma mb).win1,
          wout0 := (pairCounts ma mb).wout0, wout1 := (pairCounts ma mb).wout1 } := rfl
    rw [hdiff, ← pop6_eq_card mb]
    have hv : (pairCounts ma 0).vin0 = (pairCounts ma mb).vin0 ∧
              (pairCounts ma 0).vin1 = (pairCounts ma mb).vin1 ∧
              (pairCounts ma 0).vin2 = (pairCounts ma mb).vin2 ∧
              (pairCounts ma 0).vin3 = (pairCounts ma mb).vin3 ∧
              (pairCounts ma 0).vout0 = (pairCounts ma mb).vout0 ∧
              (pairCounts ma 0).vout1 = (pairCounts ma mb).vout1 ∧
              (pairCounts ma 0).vout2 = (pairCounts ma mb).vout2 ∧
              (pairCounts ma 0).vout3 = (pairCounts ma mb).vout3 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
    split_ifs <;> ring
  have hswitch_sum :
      ∑ q : TileSwitch 3 4, (switchWeight iw q : ℝ) *
        dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (embSwitch n q) pt st (torusCycleInd n) =
      ∑ ma ∈ Finset.range 4096,
        ((submasksOf (checkerMask34 ma)).map fun mb ↦
          (((iw.w0 * (pairCounts ma mb).win0 + iw.w1 * (pairCounts ma mb).win1 : ℕ) : ℝ) *
            (if 1 ≤ pop6 mb then pt ^ pop12 ma * (1 - pt) ^ (12 - pop12 ma) *
              st ^ (pop6 mb - 1) * (1 - st) ^ (pop6 (checkerMask34 ma) - pop6 mb) else 0) -
           ((iw.w0 * (pairCounts ma mb).wout0 + iw.w1 * (pairCounts ma mb).wout1 : ℕ) : ℝ) *
            (if pop6 mb < pop6 (checkerMask34 ma) then pt ^ pop12 ma * (1 - pt) ^ (12 - pop12 ma) *
              st ^ pop6 mb * (1 - st) ^ (pop6 (checkerMask34 ma) - 1 - pop6 mb) else 0)) *
          gTile n 3 4 pt st (maskToSites34 ma) (maskToSwitches34 mb)).sum := by
    have h1 : ∀ q : TileSwitch 3 4,
        dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (embSwitch n q) pt st (torusCycleInd n) =
        ∑ a ∈ (Finset.univ : Finset (TileSite 3 4)).powerset,
          (pt ^ a.card * (1 - pt) ^ (12 - a.card)) *
          (if q ∈ checkerSet a then
            ∑ b ∈ (checkerSet a).powerset,
              (if q ∈ b then st ^ (b.card - 1) * (1 - st) ^ ((checkerSet a).card - b.card)
               else -(st ^ b.card * (1 - st) ^ ((checkerSet a).card - 1 - b.card))) *
              gTile n 3 4 pt st a b
           else 0) := by
      intro q
      rw [dSwitch_torusCycle_eq_tile hn q pt st]
      unfold prodMean
      apply Finset.sum_congr rfl; intro a ha
      have hcard : (Finset.univ : Finset (TileSite 3 4)).card = 12 := by simp [TileSite]
      have hsdiff : ((Finset.univ : Finset (TileSite 3 4)) \ a).card = 12 - a.card := by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ha), hcard]
      dsimp only
      rw [hsdiff, coordDeriv_gTile_checker hn hpt0 hpt1 hst0 hst1 a q]
      split_ifs with hq
      · rw [coordDeriv_eq_sum_powerset _ hq]
      · rfl
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm, sum_powerset_sites_eq_range]
    apply Finset.sum_congr rfl; intro ma _
    have hpopA : (maskToSites34 ma).card = pop12 ma := (pop12_eq_card ma).symm
    have hpopC : (checkerSet (maskToSites34 ma)).card = pop6 (checkerMask34 ma) := by
      rw [← maskToSwitches34_checkerMask34 ma, pop6_eq_card]
    have hpull :
        ∑ q : TileSwitch 3 4, (switchWeight iw q : ℝ) *
          ((pt ^ (maskToSites34 ma).card * (1 - pt) ^ (12 - (maskToSites34 ma).card)) *
            (if q ∈ checkerSet (maskToSites34 ma) then
              ∑ b ∈ (checkerSet (maskToSites34 ma)).powerset,
                (if q ∈ b then st ^ (b.card - 1) * (1 - st) ^ ((checkerSet (maskToSites34 ma)).card - b.card)
                 else -(st ^ b.card * (1 - st) ^ ((checkerSet (maskToSites34 ma)).card - 1 - b.card))) *
                gTile n 3 4 pt st (maskToSites34 ma) b
             else 0)) =
        ∑ b ∈ (checkerSet (maskToSites34 ma)).powerset,
          (pt ^ pop12 ma * (1 - pt) ^ (12 - pop12 ma)) *
          (∑ q : TileSwitch 3 4,
            if q ∈ checkerSet (maskToSites34 ma) then
              (switchWeight iw q : ℝ) *
                (if q ∈ b then st ^ (b.card - 1) * (1 - st) ^ (pop6 (checkerMask34 ma) - b.card)
                 else -(st ^ b.card * (1 - st) ^ (pop6 (checkerMask34 ma) - 1 - b.card)))
            else 0) * gTile n 3 4 pt st (maskToSites34 ma) b := by
      have hstep : ∀ q : TileSwitch 3 4,
          (switchWeight iw q : ℝ) *
            ((pt ^ (maskToSites34 ma).card * (1 - pt) ^ (12 - (maskToSites34 ma).card)) *
              (if q ∈ checkerSet (maskToSites34 ma) then
                ∑ b ∈ (checkerSet (maskToSites34 ma)).powerset,
                  (if q ∈ b then st ^ (b.card - 1) * (1 - st) ^ ((checkerSet (maskToSites34 ma)).card - b.card)
                   else -(st ^ b.card * (1 - st) ^ ((checkerSet (maskToSites34 ma)).card - 1 - b.card))) *
                  gTile n 3 4 pt st (maskToSites34 ma) b
               else 0)) =
          ∑ b ∈ (checkerSet (maskToSites34 ma)).powerset,
            (pt ^ pop12 ma * (1 - pt) ^ (12 - pop12 ma)) *
            (if q ∈ checkerSet (maskToSites34 ma) then
              (switchWeight iw q : ℝ) *
                (if q ∈ b then st ^ (b.card - 1) * (1 - st) ^ (pop6 (checkerMask34 ma) - b.card)
                 else -(st ^ b.card * (1 - st) ^ (pop6 (checkerMask34 ma) - 1 - b.card)))
             else 0) * gTile n 3 4 pt st (maskToSites34 ma) b := by
        intro q
        rw [hpopA, hpopC]
        split_ifs with hq
        · rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring
        · simp
      simp_rw [hstep]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull, sum_powerset_checker_eq_submasks ma]
    congr 1; apply List.map_congr_left; intro mb hmb
    have hmb' : mb < 64 ∧ ((mb &&& checkerMask34 ma) == mb) = true := by
      simpa [submasksOf] using hmb
    have hsub := (submask_iff_subset hmb'.1).mp hmb'.2
    have hpopB : (maskToSwitches34 mb).card = pop6 mb := (pop6_eq_card mb).symm
    have hble : pop6 mb ≤ pop6 (checkerMask34 ma) := by
      rw [← hpopB, ← hpopC]; exact Finset.card_le_card hsub
    have hinner :
        (∑ q : TileSwitch 3 4,
          if q ∈ checkerSet (maskToSites34 ma) then
            (switchWeight iw q : ℝ) *
              (if q ∈ maskToSwitches34 mb then st ^ (pop6 mb - 1) * (1 - st) ^ (pop6 (checkerMask34 ma) - pop6 mb)
               else -(st ^ pop6 mb * (1 - st) ^ (pop6 (checkerMask34 ma) - 1 - pop6 mb)))
          else 0) =
        ((iw.w0 * (pairCounts ma mb).win0 + iw.w1 * (pairCounts ma mb).win1 : ℕ) : ℝ) *
          (if 1 ≤ pop6 mb then st ^ (pop6 mb - 1) * (1 - st) ^ (pop6 (checkerMask34 ma) - pop6 mb) else 0) -
        ((iw.w0 * (pairCounts ma mb).wout0 + iw.w1 * (pairCounts ma mb).wout1 : ℕ) : ℝ) *
          (if pop6 mb < pop6 (checkerMask34 ma) then st ^ pop6 mb * (1 - st) ^ (pop6 (checkerMask34 ma) - 1 - pop6 mb) else 0) := by
      have hsp : (∑ q : TileSwitch 3 4,
          if q ∈ checkerSet (maskToSites34 ma) then
            (switchWeight iw q : ℝ) *
              (if q ∈ maskToSwitches34 mb then st ^ (pop6 mb - 1) * (1 - st) ^ (pop6 (checkerMask34 ma) - pop6 mb)
               else -(st ^ pop6 mb * (1 - st) ^ (pop6 (checkerMask34 ma) - 1 - pop6 mb)))
          else 0) =
          (∑ q : TileSwitch 3 4, if q ∈ checkerSet (maskToSites34 ma) then
            (if q ∈ maskToSwitches34 mb then (switchWeight iw q : ℝ) else 0) else 0) *
            (st ^ (pop6 mb - 1) * (1 - st) ^ (pop6 (checkerMask34 ma) - pop6 mb)) -
          (∑ q : TileSwitch 3 4, if q ∈ checkerSet (maskToSites34 ma) then
            (if q ∈ maskToSwitches34 mb then (0 : ℝ) else (switchWeight iw q : ℝ)) else 0) *
            (st ^ pop6 mb * (1 - st) ^ (pop6 (checkerMask34 ma) - 1 - pop6 mb)) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro q _; split_ifs <;> ring
      rw [hsp, sum_switchWeight_in iw ma mb, sum_switchWeight_out iw ma mb]
      have hwin0 : ¬ (1 ≤ pop6 mb) →
          (iw.w0 * (pairCounts ma mb).win0 + iw.w1 * (pairCounts ma mb).win1 : ℕ) = 0 := by
        intro h0
        have hemp : maskToSwitches34 mb = ∅ := Finset.card_eq_zero.mp (by omega)
        have hzero : ∑ q : TileSwitch 3 4, (if q ∈ checkerSet (maskToSites34 ma) then
            (if q ∈ maskToSwitches34 mb then (switchWeight iw q : ℝ) else 0) else 0) = 0 := by
          simp [hemp]
        rw [sum_switchWeight_in iw ma mb] at hzero
        exact_mod_cast hzero
      have hwout0 : ¬ (pop6 mb < pop6 (checkerMask34 ma)) →
          (iw.w0 * (pairCounts ma mb).wout0 + iw.w1 * (pairCounts ma mb).wout1 : ℕ) = 0 := by
        intro hge
        have heq : maskToSwitches34 mb = checkerSet (maskToSites34 ma) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hzero : ∑ q : TileSwitch 3 4, (if q ∈ checkerSet (maskToSites34 ma) then
            (if q ∈ maskToSwitches34 mb then (0 : ℝ) else (switchWeight iw q : ℝ)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro q _
          rw [heq]; split_ifs <;> rfl
        rw [sum_switchWeight_out iw ma mb] at hzero
        exact_mod_cast hzero
      by_cases hb1 : 1 ≤ pop6 mb <;> by_cases hb2 : pop6 mb < pop6 (checkerMask34 ma)
      · simp [hb1, hb2]
      · simp only [hb1, hb2, ↓reduceIte, mul_zero, hwout0 hb2, Nat.cast_zero, zero_mul]
      · simp only [hb1, hb2, ↓reduceIte, mul_zero, hwin0 hb1, Nat.cast_zero, zero_mul]
      · simp only [hb1, hb2, ↓reduceIte, mul_zero, hwin0 hb1, hwout0 hb2, Nat.cast_zero, zero_mul]
    rw [hpopB, hinner]
    split_ifs <;> ring
  rw [hswitch_sum, hsite_sum]
  unfold enumActivePairs
  rw [list_sum_flatMap, ← List.sum_toFinset _ (List.nodup_range (n := 4096))]
  have hrf : (List.range 4096).toFinset = Finset.range 4096 := by
    ext x; simp
  rw [hrf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro ma _
  rw [List.map_map, list_mul_sum, list_mul_sum]
  have hsub_list : ∀ (l : List ℕ) (f g : ℕ → ℝ),
      (l.map f).sum - (l.map g).sum = (l.map fun x ↦ f x - g x).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith
  rw [hsub_list]
  congr 1; apply List.map_congr_left; intro mb hmb
  have hmb' : mb < 64 ∧ ((mb &&& checkerMask34 ma) == mb) = true := by
    simpa [submasksOf] using hmb
  have hsub := (submask_iff_subset hmb'.1).mp hmb'.2
  have hna : pop12 ma ≤ 12 := by
    rw [pop12_eq_card]
    have : (Finset.univ : Finset (TileSite 3 4)).card = 12 := by simp [TileSite]
    rw [← this]; exact Finset.card_le_univ _
  have hkc : pop6 (checkerMask34 ma) ≤ 6 := by
    rw [pop6_eq_card]
    have : (Finset.univ : Finset (TileSwitch 3 4)).card = 6 := by simp [TileSwitch]
    rw [← this]; exact Finset.card_le_univ _
  have hnb : pop6 mb ≤ pop6 (checkerMask34 ma) := by
    rw [pop6_eq_card, pop6_eq_card, maskToSwitches34_checkerMask34]
    exact Finset.card_le_card hsub
  simp only [Function.comp_apply]
  rw [evalUZ_bucketPoly17 iw hP hS (pop12 ma) (pop6 mb) (pop6 (checkerMask34 ma)) (pairCounts ma mb)
        hna hnb hkc t]
  dsimp only [pt, st]
  ring

/-! ### 7. Pure-kernel certificate checkers & soundness theorems -/

/-- Verify that every class representative signature matches `bdrySig34`. -/
def checkRepSigs (reps : List (ℕ × ℕ)) (sigs : List ℕ) : Bool :=
  (reps.length == sigs.length) &&
  ((reps.zip sigs).all fun ((ma, mb), sig) ↦ bdrySig34 ma mb == sig)

/-- Verify that every symmetry-transformed representative signature matches `bdrySig34`. -/
def checkRepSymSigs (reps : List (ℕ × ℕ)) (symSigs : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (reps.length == symSigs.length) &&
  ((reps.zip symSigs).all fun ((ma, mb), (s0, s1, s2, s3)) ↦
    (bdrySig34 (symA34 0 ma) (symB34 0 mb) == s0) &&
    (bdrySig34 (symA34 1 ma) (symB34 1 mb) == s1) &&
    (bdrySig34 (symA34 2 ma) (symB34 2 mb) == s2) &&
    (bdrySig34 (symA34 3 ma) (symB34 3 mb) == s3))

/-- Verify a shard of active pairs `(ma, mb, c, sym, bIdx)` against `repSigTrie`. -/
def checkPairSigs (M : ℕ) (repSigTrie : BinTrie ℕ 10)
    (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  ps.all fun (ma, mb, c, sym, _) ↦
    decide (c < M) && (bdrySig34 (symA34 sym ma) (symB34 sym mb) == repSigTrie.get c)

/-- Accumulate `pairCounts` over `allPairs` into a depth-12 `BinTrie` indexed by `bIdx`. -/
def accumBuckets (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : BinTrie BucketCounts 12 :=
  ps.foldl (fun tr (ma, mb, _, _, bIdx) ↦ tr.modify bIdx (fun old ↦ old.add (pairCounts ma mb)))
    (BinTrie.const BucketCounts.zero 12)

/-- Verify pair coverage and exact bucket aggregation (zero `bdrySig34` calls). -/
def checkBuckets (M : ℕ) (buckets : List AggBucket)
    (allPairs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let B := buckets.length
  let metaTrie : BinTrie (ℕ × ℕ × ℕ × ℕ) 12 :=
    BinTrie.ofList (0, 0, 0, 0) 12 (buckets.map fun b ↦ (b.c, b.na, b.nb, b.kc))
  let accTrie := accumBuckets allPairs
  decide (B ≤ 4096) &&
  (allPairs.map (fun p ↦ (p.1, p.2.1)) == enumActivePairs) &&
  (allPairs.all fun (ma, mb, c, _, bIdx) ↦
    decide (bIdx < B) &&
    (metaTrie.get bIdx == (c, pop12 ma, pop6 mb, pop6 (checkerMask34 ma)))) &&
  ((List.range B).zip buckets |>.all fun (i, b) ↦
    decide (b.c < M ∧ b.na ≤ 12 ∧ b.nb ≤ b.kc ∧ b.kc ≤ 6) &&
    (accTrie.get i == b.cnt))

def getSymSig (quad : ℕ × ℕ × ℕ × ℕ) (sym : ℕ) : ℕ :=
  match sym with
  | 0 => quad.1
  | 1 => quad.2.1
  | 2 => quad.2.2.1
  | _ => quad.2.2.2

/-- Verify all Hasse edges `(u, v, sym)` via precomputed symmetry signatures. -/
def checkHasse (M : ℕ) (repSigTrie : BinTrie ℕ 10)
    (repSymSigTrie : BinTrie (ℕ × ℕ × ℕ × ℕ) 10)
    (hasseEdges : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (hasseEdges.length ≤ 8192) &&
  (hasseEdges.all fun (u, v, sym) ↦
    let su := getSymSig (repSymSigTrie.get u) sym
    let sv := repSigTrie.get v
    decide (u < M ∧ v < M ∧ sym < 4) && ((su &&& sv) == su))

/-- Compute `(c, bucketPoly17)` once per bucket for an interval. -/
def accumBucketPolys (iw : IntervalWeights) (buckets : List AggBucket) : List (ℕ × List ℤ) :=
  buckets.map fun b ↦ (b.c, bucketPoly17 iw b.na b.nb b.kc b.cnt)

/-- Fold mode-`m` coefficients from `polys` into an `IntTrie 10`. -/
def buildModeTrie (polys : List (ℕ × List ℤ)) (m : ℕ) : IntTrie 10 :=
  polys.foldl (fun tr (c, p) ↦ tr.addAt c (p.getD m 0)) (IntTrie.zero 10)

/-- Verify all 18 Bernstein modes for a single interval using `hasseTrie`. -/
def checkIntervalFlows (M : ℕ) (iw : IntervalWeights) (buckets : List AggBucket)
    (hasseLen : ℕ) (hasseTrie : BinTrie (ℕ × ℕ) 13)
    (flowModes : List (List (ℕ × ℤ))) : Bool :=
  let polys := accumBucketPolys iw buckets
  (flowModes.length == 18) &&
  (((List.range 18).zip flowModes).all fun (m, fList) ↦
    let dTrie := buildModeTrie polys m
    let edges := fList.map fun (idx, f) ↦
      let uv := hasseTrie.get idx
      (uv.1, uv.2, f)
    let fTrie := buildNetFlowTrie 10 edges
    (fList.all fun (idx, f) ↦ decide (idx < hasseLen ∧ 0 ≤ f)) &&
    ((List.range M).all fun c ↦ decide (dTrie.get c ≤ fTrie.get c)))

theorem accumBuckets_foldl_sum (iw : IntervalWeights) (hP : (iw.P : ℝ) ≠ 0) (hS : (iw.S : ℝ) ≠ 0)
    (buckets : List AggBucket) (hB : buckets.length ≤ 4096)
    (hvalid : ∀ i (hi : i < buckets.length),
      (buckets[i]).na ≤ 12 ∧ (buckets[i]).nb ≤ (buckets[i]).kc ∧ (buckets[i]).kc ≤ 6)
    (gRep : ℕ → ℝ) (t : ℝ) :
    ∀ (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (tr : BinTrie BucketCounts 12),
      (∀ p ∈ ps, ∃ (hi : p.2.2.2.2 < buckets.length),
        (buckets[p.2.2.2.2]).c = p.2.2.1 ∧
        (buckets[p.2.2.2.2]).na = pop12 p.1 ∧
        (buckets[p.2.2.2.2]).nb = pop6 p.2.1 ∧
        (buckets[p.2.2.2.2]).kc = pop6 (checkerMask34 p.1)) →
      (∑ i ∈ Finset.range buckets.length,
        if hi : i < buckets.length then
          evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc
            ((ps.foldl (fun tr (ma, mb, _, _, bIdx) ↦ tr.modify bIdx (fun old ↦ old.add (pairCounts ma mb))) tr).get i)) t *
            gRep (buckets[i]).c
        else 0) =
      (∑ i ∈ Finset.range buckets.length,
        if hi : i < buckets.length then
          evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc (tr.get i)) t *
            gRep (buckets[i]).c
        else 0) +
      (ps.map fun p ↦
        evalUZ (bucketPoly17 iw (pop12 p.1) (pop6 p.2.1) (pop6 (checkerMask34 p.1)) (pairCounts p.1 p.2.1)) t *
          gRep p.2.2.1).sum
  | [], tr, _ => by simp
  | (ma, mb, c, sym, bIdx) :: rest, tr, hps => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hhead := hps (ma, mb, c, sym, bIdx) (by simp)
    obtain ⟨hbIdx, hc, hna, hnb, hkc⟩ := hhead
    have hrest : ∀ p ∈ rest, ∃ (hi : p.2.2.2.2 < buckets.length),
        (buckets[p.2.2.2.2]).c = p.2.2.1 ∧
        (buckets[p.2.2.2.2]).na = pop12 p.1 ∧
        (buckets[p.2.2.2.2]).nb = pop6 p.2.1 ∧
        (buckets[p.2.2.2.2]).kc = pop6 (checkerMask34 p.1) :=
      fun p hp ↦ hps p (List.mem_cons_of_mem _ hp)
    rw [accumBuckets_foldl_sum iw hP hS buckets hB hvalid gRep t rest _ hrest]
    have hstep :
        (∑ i ∈ Finset.range buckets.length,
          if hi : i < buckets.length then
            evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc
              ((tr.modify bIdx (fun old ↦ old.add (pairCounts ma mb))).get i)) t * gRep (buckets[i]).c
          else 0) =
        (∑ i ∈ Finset.range buckets.length,
          if hi : i < buckets.length then
            evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc (tr.get i)) t * gRep (buckets[i]).c
          else 0) +
        evalUZ (bucketPoly17 iw (pop12 ma) (pop6 mb) (pop6 (checkerMask34 ma)) (pairCounts ma mb)) t * gRep c := by
      have hsingle :
          evalUZ (bucketPoly17 iw (pop12 ma) (pop6 mb) (pop6 (checkerMask34 ma)) (pairCounts ma mb)) t * gRep c =
          ∑ i ∈ Finset.range buckets.length,
            if i = bIdx then
              evalUZ (bucketPoly17 iw (pop12 ma) (pop6 mb) (pop6 (checkerMask34 ma)) (pairCounts ma mb)) t * gRep c
            else 0 := by
        rw [Finset.sum_ite_eq' (Finset.range buckets.length) bIdx]
        simp [Finset.mem_range.mpr hbIdx]
      rw [hsingle, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < buckets.length := Finset.mem_range.mp hi
      simp only [hi', ↓reduceDIte]
      have h212 : (2 : ℕ) ^ 12 = 4096 := by norm_num
      rw [BinTrie.get_modify tr bIdx i _ (by rw [h212]; exact lt_of_lt_of_le hbIdx hB) (by rw [h212]; exact lt_of_lt_of_le hi' hB)]
      by_cases hib : bIdx = i
      · subst hib
        simp only [↓reduceIte]
        obtain ⟨hv1, hv2, hv3⟩ := hvalid bIdx hbIdx
        rw [evalUZ_bucketPoly17_add iw hP hS _ _ _ _ _ hv1 hv2 hv3 t, hc, hna, hnb, hkc]
        ring
      · have hib' : ¬ (i = bIdx) := fun h ↦ hib h.symm
        simp [hib, hib']
    rw [hstep]; ring

theorem buildModeTrie_foldl_sum {M : ℕ} (hM : M ≤ 1024) (m : ℕ) (gRep : ℕ → ℝ) :
    ∀ (polys : List (ℕ × List ℤ)) (tr : IntTrie 10),
      (∀ p ∈ polys, p.1 < M) →
      (∑ c : Fin M, ((polys.foldl (fun tr (c, p) ↦ tr.addAt c (p.getD m 0)) tr).get c.val : ℝ) * gRep c.val) =
      (∑ c : Fin M, ((tr.get c.val : ℤ) : ℝ) * gRep c.val) +
      (polys.map fun (c, p) ↦ ((p.getD m 0 : ℤ) : ℝ) * gRep c).sum
  | [], tr, _ => by simp
  | (c0, p0) :: rest, tr, hpolys => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hc0 : c0 < M := hpolys (c0, p0) (by simp)
    rw [buildModeTrie_foldl_sum hM m gRep rest _ (fun p hp ↦ hpolys p (List.mem_cons_of_mem _ hp))]
    have hstep :
        (∑ c : Fin M, (((tr.addAt c0 (p0.getD m 0)).get c.val : ℤ) : ℝ) * gRep c.val) =
        (∑ c : Fin M, ((tr.get c.val : ℤ) : ℝ) * gRep c.val) + ((p0.getD m 0 : ℤ) : ℝ) * gRep c0 := by
      have hsingle :
          ((p0.getD m 0 : ℤ) : ℝ) * gRep c0 =
          ∑ c : Fin M, if c = ⟨c0, hc0⟩ then ((p0.getD m 0 : ℤ) : ℝ) * gRep c0 else 0 := by
        rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin M)) (⟨c0, hc0⟩ : Fin M)]; simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsingle, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _
      have h210 : (2 : ℕ) ^ 10 = 1024 := by norm_num
      rw [IntTrie.get_addAt tr c0 c.val (p0.getD m 0) (by rw [h210]; omega) (by rw [h210]; omega)]
      have hfin : (c = ⟨c0, hc0⟩) ↔ (c0 = c.val) := by
        simp [Fin.ext_iff, eq_comm]
      by_cases hcc : c0 = c.val
      · simp only [hcc, ↓reduceIte, hfin, Int.cast_add]; ring
      · simp only [hcc, ↓reduceIte, hfin, add_zero]
    rw [hstep]; ring

/-- Master interval monotonicity theorem for a certified `3×4` interval. -/
theorem interval_monotone_of_cert
    {M : ℕ} (hM : M ≤ 1024)
    (reps : List (ℕ × ℕ)) (hreps_len : reps.length = M)
    (repSigs : List ℕ) (hrepSigs : checkRepSigs reps repSigs = true)
    (repSymSigs : List (ℕ × ℕ × ℕ × ℕ)) (hrepSymSigs : checkRepSymSigs reps repSymSigs = true)
    (buckets : List AggBucket)
    (allPairs : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hpairSigs : checkPairSigs M (BinTrie.ofList 0 10 repSigs) allPairs = true)
    (hbuckets : checkBuckets M buckets allPairs = true)
    (hasseEdges : List (ℕ × ℕ × ℕ))
    (hhasse : checkHasse M (BinTrie.ofList 0 10 repSigs)
      (BinTrie.ofList (0, 0, 0, 0) 10 repSymSigs) hasseEdges = true)
    (iw : IntervalWeights)
    (hP : 0 < iw.P) (hS : 0 < iw.S)
    (hp0 : iw.p0 ≤ iw.P) (hp1 : iw.p1 ≤ iw.P)
    (hs0 : iw.s0 ≤ iw.S) (hs1 : iw.s1 ≤ iw.S)
    (hUW : 4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 = 4 * iw.w0 + 2 * iw.w1)
    (hUpos : 0 < 4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3)
    (flowModes : List (List (ℕ × ℤ)))
    (hflows : checkIntervalFlows M iw buckets hasseEdges.length
      (BinTrie.ofList (0, 0) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1))) flowModes = true)
    {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ
      ((iw.p0 : ℝ) / (iw.P : ℝ)) ((iw.s0 : ℝ) / (iw.S : ℝ)) (torusCycleInd n) ≤
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ
      ((iw.p1 : ℝ) / (iw.P : ℝ)) ((iw.s1 : ℝ) / (iw.S : ℝ)) (torusCycleInd n) := by
  have hP0 : (iw.P : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP
  have hS0 : (iw.S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  have hPpos : (0 : ℝ) < (iw.P : ℝ) := by exact_mod_cast hP
  have hSpos : (0 : ℝ) < (iw.S : ℝ) := by exact_mod_cast hS
  -- Unpack repSigs and repSymSigs checks
  simp only [checkRepSigs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrepSigs
  have hsig_len : repSigs.length = M := by omega
  have hsig_eq : ∀ c (hc : c < M), bdrySig34 (reps[c]'(by omega)).1 (reps[c]'(by omega)).2 = repSigs[c]'(by omega) := by
    intro c hc
    have hmem : (reps[c]'(by omega), repSigs[c]'(by omega)) ∈ reps.zip repSigs := by
      rw [List.mem_iff_getElem]
      refine ⟨c, by simp [hreps_len, hsig_len, hc], ?_⟩
      simp [List.getElem_zip]
    simpa using hrepSigs.2 _ hmem
  simp only [checkRepSymSigs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrepSymSigs
  have hsym_len : repSymSigs.length = M := by omega
  have hsym_eq : ∀ c (hc : c < M) (sym : ℕ), sym < 4 →
      bdrySig34 (symA34 sym (reps[c]'(by omega)).1) (symB34 sym (reps[c]'(by omega)).2) =
      getSymSig (repSymSigs[c]'(by omega)) sym := by
    intro c hc sym hsym
    have hmem : (reps[c]'(by omega), repSymSigs[c]'(by omega)) ∈ reps.zip repSymSigs := by
      rw [List.mem_iff_getElem]
      refine ⟨c, by simp [hreps_len, hsym_len, hc], ?_⟩
      simp [List.getElem_zip]
    have h4 := hrepSymSigs.2 _ hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    rcases sym with _ | _ | _ | _ | _
    · exact h4.1.1.1
    · exact h4.1.1.2
    · exact h4.1.2
    · exact h4.2
    · omega
  -- Unpack checkBuckets
  simp only [checkBuckets, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hbuckets
  obtain ⟨⟨⟨hB_le, hcov⟩, hpair_meta⟩, hbuck_ok⟩ := hbuckets
  have hbuck_valid : ∀ i (hi : i < buckets.length),
      (buckets[i]).c < M ∧ (buckets[i]).na ≤ 12 ∧ (buckets[i]).nb ≤ (buckets[i]).kc ∧ (buckets[i]).kc ≤ 6 ∧
      (accumBuckets allPairs).get i = (buckets[i]).cnt := by
    intro i hi
    have hmem : (i, buckets[i]) ∈ (List.range buckets.length).zip buckets := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hi], ?_⟩
      simp [List.getElem_zip]
    have hb := hbuck_ok _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    exact ⟨hb.1.1, hb.1.2.1, hb.1.2.2.1, hb.1.2.2.2, hb.2⟩
  -- Unpack checkPairSigs
  simp only [checkPairSigs, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpairSigs
  -- Unpack checkHasse
  simp only [checkHasse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hhasse
  obtain ⟨hhasse_len, hhasse_ok⟩ := hhasse
  -- Unpack checkIntervalFlows
  simp only [checkIntervalFlows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hflows
  obtain ⟨hfm_len, hfm_ok⟩ := hflows
  -- Define linear segment F(t) = -switchMean (pt t) (st t) (torusCycleInd n)
  let pfun : ℝ → ℝ := fun t ↦ ((1 - t) * (iw.p0 : ℝ) + t * (iw.p1 : ℝ)) / (iw.P : ℝ)
  let sfun : ℝ → ℝ := fun t ↦ ((1 - t) * (iw.s0 : ℝ) + t * (iw.s1 : ℝ)) / (iw.S : ℝ)
  let F : ℝ → ℝ := fun t ↦ -switchMean (Finset.univ : Finset (Torus n)) Finset.univ (pfun t) (sfun t) (torusCycleInd n)
  have hF_le : F 1 ≤ F 0 := by
    apply antitone_of_hasDerivAt_nonpos
    intro t ht
    refine ⟨-((Fintype.card (Torus n) : ℝ) *
        ((((iw.p1 : ℝ) - (iw.p0 : ℝ)) / (iw.P : ℝ)) *
          dSite (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) +
        (((iw.s1 : ℝ) - (iw.s0 : ℝ)) / (iw.S : ℝ)) *
          dSwitch (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n))), ?_, ?_⟩
    swap
    · 
      have hp_deriv : HasDerivAt pfun (((iw.p1 : ℝ) - (iw.p0 : ℝ)) / (iw.P : ℝ)) t := by
        have hlin : pfun = fun x ↦ ((iw.p0 : ℝ) / (iw.P : ℝ)) + (((iw.p1 : ℝ) - (iw.p0 : ℝ)) / (iw.P : ℝ)) * x := by
          ext x; dsimp only [pfun]; field_simp [hP0]; ring
        rw [hlin]
        simpa using ((hasDerivAt_id t).const_mul (((iw.p1 : ℝ) - (iw.p0 : ℝ)) / (iw.P : ℝ))).const_add ((iw.p0 : ℝ) / (iw.P : ℝ))
      have hs_deriv : HasDerivAt sfun (((iw.s1 : ℝ) - (iw.s0 : ℝ)) / (iw.S : ℝ)) t := by
        have hlin : sfun = fun x ↦ ((iw.s0 : ℝ) / (iw.S : ℝ)) + (((iw.s1 : ℝ) - (iw.s0 : ℝ)) / (iw.S : ℝ)) * x := by
          ext x; dsimp only [sfun]; field_simp [hS0]; ring
        rw [hlin]
        simpa using ((hasDerivAt_id t).const_mul (((iw.s1 : ℝ) - (iw.s0 : ℝ)) / (iw.S : ℝ))).const_add ((iw.s0 : ℝ) / (iw.S : ℝ))
      have hsm := (hasDerivAt_switchMean (Finset.univ : Finset (Torus n)) Finset.univ (torusCycleInd n)
        hp_deriv hs_deriv).neg
      have hsumV : ∑ v ∈ (Finset.univ : Finset (Torus n)),
          dSite (Finset.univ : Finset (Torus n)) Finset.univ v (pfun t) (sfun t) (torusCycleInd n) =
          (Fintype.card (Torus n) : ℝ) *
          dSite (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) := by
        have : ∀ v ∈ (Finset.univ : Finset (Torus n)),
            dSite (Finset.univ : Finset (Torus n)) Finset.univ v (pfun t) (sfun t) (torusCycleInd n) =
            dSite (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) :=
          fun v _ ↦ dSite_torusCycle_eq v (pfun t) (sfun t)
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsumQ : ∑ q ∈ (Finset.univ : Finset (Torus n)),
          dSwitch (Finset.univ : Finset (Torus n)) Finset.univ q (pfun t) (sfun t) (torusCycleInd n) =
          (Fintype.card (Torus n) : ℝ) *
          dSwitch (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) := by
        have : ∀ q ∈ (Finset.univ : Finset (Torus n)),
            dSwitch (Finset.univ : Finset (Torus n)) Finset.univ q (pfun t) (sfun t) (torusCycleInd n) =
            dSwitch (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) :=
          fun q _ ↦ dSwitch_torusCycle_eq q (pfun t) (sfun t)
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      convert hsm using 1
      rw [hsumV, hsumQ]; ring
    · obtain ⟨ht0, ht1⟩ := ht
      have hpt0 : 0 ≤ pfun t := by
        dsimp only [pfun]; apply div_nonneg _ hPpos.le
        have h1 : (0 : ℝ) ≤ 1 - t := by linarith
        positivity
      have hpt1 : pfun t ≤ 1 := by
        dsimp only [pfun]; rw [div_le_one hPpos]
        have hp0' : (iw.p0 : ℝ) ≤ (iw.P : ℝ) := by exact_mod_cast hp0
        have hp1' : (iw.p1 : ℝ) ≤ (iw.P : ℝ) := by exact_mod_cast hp1
        nlinarith
      have hst0 : 0 ≤ sfun t := by
        dsimp only [sfun]; apply div_nonneg _ hSpos.le
        have h1 : (0 : ℝ) ≤ 1 - t := by linarith
        positivity
      have hst1 : sfun t ≤ 1 := by
        dsimp only [sfun]; rw [div_le_one hSpos]
        have hs0' : (iw.s0 : ℝ) ≤ (iw.S : ℝ) := by exact_mod_cast hs0
        have hs1' : (iw.s1 : ℝ) ≤ (iw.S : ℝ) := by exact_mod_cast hs1
        nlinarith
      -- Define gRep on class indices
      let gRep : ℕ → ℝ := fun c ↦
        if hc : c < M then
          gTile n 3 4 (pfun t) (sfun t)
            (maskToSites34 (reps[c]'(by omega)).1) (maskToSwitches34 (reps[c]'(by omega)).2)
        else 0
      -- Step 1: weighted derivative equals enumActivePairs sum
      have hwd := weighted_deriv_eq_enumActivePairs hn iw hP0 hS0 t hpt0 hpt1 hst0 hst1
      -- Step 2: rewrite enumActivePairs sum using allPairs and gRep
      have hall_eq :
          (enumActivePairs.map fun p ↦
            evalUZ (bucketPoly17 iw (pop12 p.1) (pop6 p.2) (pop6 (checkerMask34 p.1)) (pairCounts p.1 p.2)) t *
              gTile n 3 4 (pfun t) (sfun t) (maskToSites34 p.1) (maskToSwitches34 p.2)).sum =
          (allPairs.map fun p ↦
            evalUZ (bucketPoly17 iw (pop12 p.1) (pop6 p.2.1) (pop6 (checkerMask34 p.1)) (pairCounts p.1 p.2.1)) t *
              gRep p.2.2.1).sum := by
        rw [← hcov, List.map_map]
        congr 1; apply List.map_congr_left; intro p hp
        obtain ⟨ma, mb, c, sym, bIdx⟩ := p
        have hps := hpairSigs (ma, mb, c, sym, bIdx) hp
        obtain ⟨hcM, hsig_match⟩ := hps
        dsimp only at hcM hsig_match
        have hget : (BinTrie.ofList 0 10 repSigs).get c = repSigs[c]'(by omega) :=
          BinTrie.get_ofList 0 10 repSigs c (by rw [show (2 : ℕ) ^ 10 = 1024 by norm_num]; omega) (by omega)
        rw [hget, ← hsig_eq c hcM] at hsig_match
        have hg : gTile n 3 4 (pfun t) (sfun t) (maskToSites34 ma) (maskToSwitches34 mb) = gRep c := by
          dsimp only [gRep]
          rw [dif_pos hcM]
          exact gTile_eq_of_sig_eq hn hpt0 hpt1 hst0 hst1 (sym := sym) (beq_iff_eq.mpr hsig_match)
        simp only [Function.comp_apply, hg]
      -- Step 3: aggregate allPairs into buckets
      have hpair_meta' : ∀ p ∈ allPairs, ∃ (hi : p.2.2.2.2 < buckets.length),
          (buckets[p.2.2.2.2]).c = p.2.2.1 ∧
          (buckets[p.2.2.2.2]).na = pop12 p.1 ∧
          (buckets[p.2.2.2.2]).nb = pop6 p.2.1 ∧
          (buckets[p.2.2.2.2]).kc = pop6 (checkerMask34 p.1) := by
        intro p hp
        obtain ⟨ma, mb, c, sym, bIdx⟩ := p
        have hm := hpair_meta (ma, mb, c, sym, bIdx) hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
        obtain ⟨hbIdx, hmeq⟩ := hm
        have hget := BinTrie.get_ofList (0, 0, 0, 0) 12
          (buckets.map fun b ↦ (b.c, b.na, b.nb, b.kc)) bIdx (by simp; omega) (by simp; omega)
        rw [hget] at hmeq
        simp only [List.getElem_map, Prod.mk.injEq] at hmeq
        exact ⟨hbIdx, hmeq.1, hmeq.2.1, hmeq.2.2.1, hmeq.2.2.2⟩
      have hacc := accumBuckets_foldl_sum iw hP0 hS0 buckets hB_le
        (fun i hi ↦ ⟨(hbuck_valid i hi).2.1, (hbuck_valid i hi).2.2.1, (hbuck_valid i hi).2.2.2.1⟩)
        gRep t allPairs (BinTrie.const BucketCounts.zero 12) hpair_meta'
      have hzero_init :
          (∑ i ∈ Finset.range buckets.length,
            if hi : i < buckets.length then
              evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc
                ((BinTrie.const BucketCounts.zero 12).get i)) t * gRep (buckets[i]).c
            else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hi' : i < buckets.length := Finset.mem_range.mp hi
        simp only [hi', ↓reduceDIte, BinTrie.get_const]
        obtain ⟨_, hv1, hv2, hv3, _⟩ := hbuck_valid i hi'
        rw [evalUZ_bucketPoly17_zero iw hP0 hS0 _ _ _ hv1 hv2 hv3 t, zero_mul]
      rw [hzero_init, zero_add] at hacc
      have hbuck_sum :
          (allPairs.map fun p ↦
            evalUZ (bucketPoly17 iw (pop12 p.1) (pop6 p.2.1) (pop6 (checkerMask34 p.1)) (pairCounts p.1 p.2.1)) t *
              gRep p.2.2.1).sum =
          ∑ m ∈ Finset.range 18,
            t ^ m * (1 - t) ^ (17 - m) *
              (∑ c : Fin M, ((buildModeTrie (accumBucketPolys iw buckets) m).get c.val : ℝ) * gRep c.val) := by
        rw [← hacc]
        have hstep1 :
            (∑ i ∈ Finset.range buckets.length,
              if hi : i < buckets.length then
                evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc
                  ((accumBuckets allPairs).get i)) t * gRep (buckets[i]).c
              else 0) =
            ((accumBucketPolys iw buckets).map fun (c, p) ↦ evalUZ p t * gRep c).sum := by
          have hfin_eq :
              (∑ i ∈ Finset.range buckets.length,
                if hi : i < buckets.length then
                  evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc
                    ((accumBuckets allPairs).get i)) t * gRep (buckets[i]).c
                else 0) =
              ∑ i : Fin buckets.length,
                evalUZ (bucketPoly17 iw (buckets[i.val]).na (buckets[i.val]).nb (buckets[i.val]).kc
                  (buckets[i.val]).cnt) t * gRep (buckets[i.val]).c := by
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro i _
            simp only [i.isLt, ↓reduceDIte, (hbuck_valid i.val i.isLt).2.2.2.2]
          rw [hfin_eq]
          have hlist_range : ∀ (l : List AggBucket) (f : AggBucket → ℝ),
              (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
            intro l f
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
                Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
          unfold accumBucketPolys
          rw [List.map_map, hlist_range]
          rfl
        change (∑ i ∈ Finset.range buckets.length,
            if hi : i < buckets.length then
              evalUZ (bucketPoly17 iw (buckets[i]).na (buckets[i]).nb (buckets[i]).kc
                ((accumBuckets allPairs).get i)) t * gRep (buckets[i]).c
            else 0) = _
        rw [hstep1]
        have hpoly_len : ∀ x ∈ accumBucketPolys iw buckets, x.2.length = 18 := by
          intro x hx
          rw [accumBucketPolys, List.mem_map] at hx
          obtain ⟨b, hb, rfl⟩ := hx
          rw [List.mem_iff_getElem] at hb
          obtain ⟨i, hi, rfl⟩ := hb
          obtain ⟨_, hv1, hv2, hv3, _⟩ := hbuck_valid i hi
          exact bucketPoly17_length iw _ _ _ _ hv1 hv2 hv3
        have hpoly_c : ∀ x ∈ accumBucketPolys iw buckets, x.1 < M := by
          intro x hx
          rw [accumBucketPolys, List.mem_map] at hx
          obtain ⟨b, hb, rfl⟩ := hx
          rw [List.mem_iff_getElem] at hb
          obtain ⟨i, hi, rfl⟩ := hb
          exact (hbuck_valid i hi).1
        have hswap :
            ((accumBucketPolys iw buckets).map fun (c, p) ↦ evalUZ p t * gRep c).sum =
            ∑ m ∈ Finset.range 18,
              t ^ m * (1 - t) ^ (17 - m) *
                ((accumBucketPolys iw buckets).map fun (c, p) ↦ ((p.getD m 0 : ℤ) : ℝ) * gRep c).sum := by
          have hgen : ∀ (l : List (ℕ × List ℤ)), (∀ x ∈ l, x.2.length = 18) →
              (l.map fun (c, p) ↦ evalUZ p t * gRep c).sum =
              ∑ m ∈ Finset.range 18,
                t ^ m * (1 - t) ^ (17 - m) * (l.map fun (c, p) ↦ ((p.getD m 0 : ℤ) : ℝ) * gRep c).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))]
              have hx18 : x.2.length = 18 := hl x (by simp)
              unfold evalUZ
              rw [hx18, Finset.sum_mul, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro m _; ring
          exact hgen _ hpoly_len
        rw [hswap]
        apply Finset.sum_congr rfl; intro m _
        apply congrArg (t ^ m * (1 - t) ^ (17 - m) * ·)
        unfold buildModeTrie
        rw [buildModeTrie_foldl_sum hM m gRep _ (IntTrie.zero 10) hpoly_c]
        simp [IntTrie.get_zero]
      -- Step 4: each Bernstein mode is ≤ 0 by flow dominance
      have hsum_nonpos :
          ∑ m ∈ Finset.range 18,
            t ^ m * (1 - t) ^ (17 - m) *
              (∑ c : Fin M, ((buildModeTrie (accumBucketPolys iw buckets) m).get c.val : ℝ) * gRep c.val) ≤ 0 := by
        apply Finset.sum_nonpos; intro m hm
        have hm18 : m < 18 := Finset.mem_range.mp hm
        have hbasis_nonneg : 0 ≤ t ^ m * (1 - t) ^ (17 - m) :=
          mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (sub_nonneg.mpr ht1) _)
        apply mul_nonpos_of_nonneg_of_nonpos hbasis_nonneg
        have hmem_fm : (m, flowModes[m]'(by omega)) ∈ (List.range 18).zip flowModes := by
          rw [List.mem_iff_getElem]
          refine ⟨m, by simp [hfm_len, hm18], ?_⟩
          simp [List.getElem_zip]
        have hmode := hfm_ok _ hmem_fm
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmode
        obtain ⟨hfList_ok, hdom_ok⟩ := hmode
        let hasseTrie := BinTrie.ofList (0, 0) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1))
        let edges := (flowModes[m]'(by omega)).map fun (idx, f) ↦
          let uv := hasseTrie.get idx; (uv.1, uv.2, f)
        have hle_rel : ∀ u v : Fin M, gRep u.val ≤ gRep v.val → gRep u.val ≤ gRep v.val := fun _ _ h ↦ h
        refine sum_mul_nonpos_of_int_trie (M := M) (depth := 10) hM
          (le := fun u v ↦ gRep u.val ≤ gRep v.val) (g := fun c ↦ gRep c.val)
          (fun c ↦ ?_) (fun _ _ h ↦ h)
          (fun c ↦ (buildModeTrie (accumBucketPolys iw buckets) m).get c.val)
          edges ?_ ?_
        · dsimp only [gRep]; rw [dif_pos c.isLt]; exact gTile_nonneg hpt0 hpt1 hst0 hst1 _ _
        · intro e he
          rw [List.mem_map] at he
          obtain ⟨⟨idx, f⟩, hmem_f, rfl⟩ := he
          have hidx_f := hfList_ok (idx, f) hmem_f
          obtain ⟨hidx_lt, hf0⟩ := hidx_f
          have hget_h := BinTrie.get_ofList (0, 0) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1)) idx
            (by simp; omega) (by simp; omega)
          dsimp only [hasseTrie]
          rw [hget_h, List.getElem_map]
          have hhe := hhasse_ok (hasseEdges[idx]) (List.getElem_mem hidx_lt)
          obtain ⟨⟨huM, hvM, hsym4⟩, hsig_le⟩ := hhe
          refine ⟨huM, hvM, ?_, hf0⟩
          have hgetU := BinTrie.get_ofList (0, 0, 0, 0) 10 repSymSigs (hasseEdges[idx]).1
            (by rw [show (2 : ℕ) ^ 10 = 1024 by norm_num, hsym_len]; exact hM) (by rw [hsym_len]; exact huM)
          have hgetV := BinTrie.get_ofList 0 10 repSigs (hasseEdges[idx]).2.1
            (by rw [show (2 : ℕ) ^ 10 = 1024 by norm_num, hsig_len]; exact hM) (by rw [hsig_len]; exact hvM)
          rw [hgetU, hgetV, ← hsym_eq _ huM _ hsym4, ← hsig_eq _ hvM] at hsig_le
          dsimp only [gRep]
          rw [dif_pos huM, dif_pos hvM]
          exact gTile_le_of_sigLe hn hpt0 hpt1 hst0 hst1 (sym := (hasseEdges[idx]).2.2) (beq_iff_eq.mpr hsig_le)
        · intro c
          exact hdom_ok c.val (List.mem_range.mpr c.isLt)
      -- Step 5: conclude derivative of F is ≤ 0
      have hcomb :
          (iw.P : ℝ) ^ 12 * (iw.S : ℝ) ^ 5 * ((iw.s0 : ℝ) - (iw.s1 : ℝ)) *
            (∑ q : TileSwitch 3 4, (switchWeight iw q : ℝ) *
              dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (embSwitch n q) (pfun t) (sfun t) (torusCycleInd n)) -
          (iw.P : ℝ) ^ 11 * (iw.S : ℝ) ^ 6 * ((iw.p1 : ℝ) - (iw.p0 : ℝ)) *
            (∑ v : TileSite 3 4, (siteWeight iw v : ℝ) *
              dSite (Finset.univ : Finset (Torus n)) Finset.univ (embSite n v) (pfun t) (sfun t) (torusCycleInd n)) ≤ 0 := by
        rw [hwd, hall_eq, hbuck_sum]; exact hsum_nonpos
      have hdV : ∑ v : TileSite 3 4, (siteWeight iw v : ℝ) *
          dSite (Finset.univ : Finset (Torus n)) Finset.univ (embSite n v) (pfun t) (sfun t) (torusCycleInd n) =
          ((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) *
          dSite (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) := by
        have : ∀ v : TileSite 3 4, (siteWeight iw v : ℝ) *
            dSite (Finset.univ : Finset (Torus n)) Finset.univ (embSite n v) (pfun t) (sfun t) (torusCycleInd n) =
            (siteWeight iw v : ℝ) *
            dSite (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) :=
          fun v ↦ congrArg _ (dSite_torusCycle_eq (embSite n v) (pfun t) (sfun t))
        simp_rw [this, ← Finset.sum_mul, sum_siteWeight]
      have hdQ : ∑ q : TileSwitch 3 4, (switchWeight iw q : ℝ) *
          dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (embSwitch n q) (pfun t) (sfun t) (torusCycleInd n) =
          ((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) *
          dSwitch (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) := by
        have : ∀ q : TileSwitch 3 4, (switchWeight iw q : ℝ) *
            dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (embSwitch n q) (pfun t) (sfun t) (torusCycleInd n) =
            (switchWeight iw q : ℝ) *
            dSwitch (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) :=
          fun q ↦ congrArg _ (dSwitch_torusCycle_eq (embSwitch n q) (pfun t) (sfun t))
        simp_rw [this, ← Finset.sum_mul, sum_switchWeight, hUW]
      rw [hdV, hdQ] at hcomb
      have hscale : (0 : ℝ) < ((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) *
          (iw.P : ℝ) ^ 12 * (iw.S : ℝ) ^ 6 := by
        have hUp : (0 : ℝ) < ((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) := by
          exact_mod_cast hUpos
        positivity
      have hinner_nonpos :
          -((((iw.p1 : ℝ) - (iw.p0 : ℝ)) / (iw.P : ℝ)) *
              dSite (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) +
            (((iw.s1 : ℝ) - (iw.s0 : ℝ)) / (iw.S : ℝ)) *
              dSwitch (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n)) ≤ 0 := by
        generalize dSite (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) = dV at hcomb ⊢
        generalize dSwitch (Finset.univ : Finset (Torus n)) Finset.univ 0 (pfun t) (sfun t) (torusCycleInd n) = dQ at hcomb ⊢
        have hfac :
            (((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) * (iw.P : ℝ) ^ 12 * (iw.S : ℝ) ^ 6) *
            (-((((iw.p1 : ℝ) - (iw.p0 : ℝ)) / (iw.P : ℝ)) * dV +
              (((iw.s1 : ℝ) - (iw.s0 : ℝ)) / (iw.S : ℝ)) * dQ)) =
            (iw.P : ℝ) ^ 12 * (iw.S : ℝ) ^ 5 * ((iw.s0 : ℝ) - (iw.s1 : ℝ)) *
              (((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) * dQ) -
            (iw.P : ℝ) ^ 11 * (iw.S : ℝ) ^ 6 * ((iw.p1 : ℝ) - (iw.p0 : ℝ)) *
              (((4 * iw.u0 + 4 * iw.u1 + 2 * iw.u2 + 2 * iw.u3 : ℕ) : ℝ) * dV) := by
          field_simp [hP0, hS0]; ring
        exact nonpos_of_mul_nonpos_right (hfac.symm ▸ hcomb) hscale
      have hcard_nonneg : (0 : ℝ) ≤ (Fintype.card (Torus n) : ℝ) := Nat.cast_nonneg _
      rw [← mul_neg]
      exact mul_nonpos_of_nonneg_of_nonpos hcard_nonneg hinner_nonpos
  have h0 : pfun 0 = (iw.p0 : ℝ) / (iw.P : ℝ) ∧ sfun 0 = (iw.s0 : ℝ) / (iw.S : ℝ) := by
    simp [pfun, sfun]
  have h1 : pfun 1 = (iw.p1 : ℝ) / (iw.P : ℝ) ∧ sfun 1 = (iw.s1 : ℝ) / (iw.S : ℝ) := by
    simp [pfun, sfun]
  dsimp only [F] at hF_le
  rw [h0.1, h0.2, h1.1, h1.2] at hF_le
  linarith

end SquareSite.Upper.DiffSub
