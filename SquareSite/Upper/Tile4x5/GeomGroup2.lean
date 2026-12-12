import SquareSite.Upper.Tile4x5Witness
import SquareSite.Upper.Tile4x5.OrbCode
import SquareSite.Upper.Tile4x5.TreeB
import SquareSite.Upper.Tile4x5.AllRuns
import SquareSite.Upper.Tile4x5.Chunk8
import SquareSite.Upper.Tile4x5.Chunk9
import SquareSite.Upper.Tile4x5.Chunk10
import SquareSite.Upper.Tile4x5.Chunk11

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace SquareSite.Upper.Tile4x5
open SquareSite SquareSite.Upper.TorusRusso SquareSite.Upper.TileVerifier SquareSite.Upper.TilePartition SquareSite.Upper.TileMaster SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Witness

private theorem hleaf_346 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 346)) =
        ((leafRunsFast 346).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 346 = leafB_346 := rfl
  have hruns : leafRunsFast 346 = leafRuns_346 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_346 2048 _ _ _ _ _ leafRuns_346 leafB_ok_346 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_347 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 347)) =
        ((leafRunsFast 347).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 347 = leafB_347 := rfl
  have hruns : leafRunsFast 347 = leafRuns_347 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_347 2048 _ _ _ _ _ leafRuns_347 leafB_ok_347 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_348 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 348)) =
        ((leafRunsFast 348).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 348 = leafB_348 := rfl
  have hruns : leafRunsFast 348 = leafRuns_348 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_348 2048 _ _ _ _ _ leafRuns_348 leafB_ok_348 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_349 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 349)) =
        ((leafRunsFast 349).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 349 = leafB_349 := rfl
  have hruns : leafRunsFast 349 = leafRuns_349 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_349 2048 _ _ _ _ _ leafRuns_349 leafB_ok_349 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_350 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 350)) =
        ((leafRunsFast 350).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 350 = leafB_350 := rfl
  have hruns : leafRunsFast 350 = leafRuns_350 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_350 2048 _ _ _ _ _ leafRuns_350 leafB_ok_350 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_351 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 351)) =
        ((leafRunsFast 351).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 351 = leafB_351 := rfl
  have hruns : leafRunsFast 351 = leafRuns_351 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_351 2048 _ _ _ _ _ leafRuns_351 leafB_ok_351 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_352 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 352)) =
        ((leafRunsFast 352).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 352 = leafB_352 := rfl
  have hruns : leafRunsFast 352 = leafRuns_352 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_352 2048 _ _ _ _ _ leafRuns_352 leafB_ok_352 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_353 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 353)) =
        ((leafRunsFast 353).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 353 = leafB_353 := rfl
  have hruns : leafRunsFast 353 = leafRuns_353 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_353 2048 _ _ _ _ _ leafRuns_353 leafB_ok_353 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_354 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 354)) =
        ((leafRunsFast 354).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 354 = leafB_354 := rfl
  have hruns : leafRunsFast 354 = leafRuns_354 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_354 2048 _ _ _ _ _ leafRuns_354 leafB_ok_354 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_355 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 355)) =
        ((leafRunsFast 355).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 355 = leafB_355 := rfl
  have hruns : leafRunsFast 355 = leafRuns_355 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_355 2048 _ _ _ _ _ leafRuns_355 leafB_ok_355 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_356 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 356)) =
        ((leafRunsFast 356).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 356 = leafB_356 := rfl
  have hruns : leafRunsFast 356 = leafRuns_356 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_356 2048 _ _ _ _ _ leafRuns_356 leafB_ok_356 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_357 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 357)) =
        ((leafRunsFast 357).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 357 = leafB_357 := rfl
  have hruns : leafRunsFast 357 = leafRuns_357 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_357 2048 _ _ _ _ _ leafRuns_357 leafB_ok_357 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_358 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 358)) =
        ((leafRunsFast 358).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 358 = leafB_358 := rfl
  have hruns : leafRunsFast 358 = leafRuns_358 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_358 2048 _ _ _ _ _ leafRuns_358 leafB_ok_358 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_359 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 359)) =
        ((leafRunsFast 359).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 359 = leafB_359 := rfl
  have hruns : leafRunsFast 359 = leafRuns_359 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_359 2048 _ _ _ _ _ leafRuns_359 leafB_ok_359 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_360 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 360)) =
        ((leafRunsFast 360).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 360 = leafB_360 := rfl
  have hruns : leafRunsFast 360 = leafRuns_360 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_360 2048 _ _ _ _ _ leafRuns_360 leafB_ok_360 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_361 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 361)) =
        ((leafRunsFast 361).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 361 = leafB_361 := rfl
  have hruns : leafRunsFast 361 = leafRuns_361 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_361 2048 _ _ _ _ _ leafRuns_361 leafB_ok_361 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_362 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 362)) =
        ((leafRunsFast 362).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 362 = leafB_362 := rfl
  have hruns : leafRunsFast 362 = leafRuns_362 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_362 2048 _ _ _ _ _ leafRuns_362 leafB_ok_362 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_363 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 363)) =
        ((leafRunsFast 363).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 363 = leafB_363 := rfl
  have hruns : leafRunsFast 363 = leafRuns_363 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_363 2048 _ _ _ _ _ leafRuns_363 leafB_ok_363 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_364 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 364)) =
        ((leafRunsFast 364).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 364 = leafB_364 := rfl
  have hruns : leafRunsFast 364 = leafRuns_364 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_364 2048 _ _ _ _ _ leafRuns_364 leafB_ok_364 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_365 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 365)) =
        ((leafRunsFast 365).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 365 = leafB_365 := rfl
  have hruns : leafRunsFast 365 = leafRuns_365 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_365 2048 _ _ _ _ _ leafRuns_365 leafB_ok_365 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_366 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 366)) =
        ((leafRunsFast 366).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 366 = leafB_366 := rfl
  have hruns : leafRunsFast 366 = leafRuns_366 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_366 2048 _ _ _ _ _ leafRuns_366 leafB_ok_366 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_367 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 367)) =
        ((leafRunsFast 367).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 367 = leafB_367 := rfl
  have hruns : leafRunsFast 367 = leafRuns_367 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_367 2048 _ _ _ _ _ leafRuns_367 leafB_ok_367 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_368 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 368)) =
        ((leafRunsFast 368).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 368 = leafB_368 := rfl
  have hruns : leafRunsFast 368 = leafRuns_368 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_368 2048 _ _ _ _ _ leafRuns_368 leafB_ok_368 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_369 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 369)) =
        ((leafRunsFast 369).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 369 = leafB_369 := rfl
  have hruns : leafRunsFast 369 = leafRuns_369 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_369 2048 _ _ _ _ _ leafRuns_369 leafB_ok_369 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_370 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 370)) =
        ((leafRunsFast 370).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 370 = leafB_370 := rfl
  have hruns : leafRunsFast 370 = leafRuns_370 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_370 2048 _ _ _ _ _ leafRuns_370 leafB_ok_370 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_371 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 371)) =
        ((leafRunsFast 371).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 371 = leafB_371 := rfl
  have hruns : leafRunsFast 371 = leafRuns_371 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_371 2048 _ _ _ _ _ leafRuns_371 leafB_ok_371 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_372 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 372)) =
        ((leafRunsFast 372).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 372 = leafB_372 := rfl
  have hruns : leafRunsFast 372 = leafRuns_372 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_372 2048 _ _ _ _ _ leafRuns_372 leafB_ok_372 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_373 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 373)) =
        ((leafRunsFast 373).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 373 = leafB_373 := rfl
  have hruns : leafRunsFast 373 = leafRuns_373 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_373 2048 _ _ _ _ _ leafRuns_373 leafB_ok_373 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_374 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 374)) =
        ((leafRunsFast 374).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 374 = leafB_374 := rfl
  have hruns : leafRunsFast 374 = leafRuns_374 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_374 2048 _ _ _ _ _ leafRuns_374 leafB_ok_374 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_375 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 375)) =
        ((leafRunsFast 375).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 375 = leafB_375 := rfl
  have hruns : leafRunsFast 375 = leafRuns_375 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_375 2048 _ _ _ _ _ leafRuns_375 leafB_ok_375 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_376 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 376)) =
        ((leafRunsFast 376).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 376 = leafB_376 := rfl
  have hruns : leafRunsFast 376 = leafRuns_376 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_376 2048 _ _ _ _ _ leafRuns_376 leafB_ok_376 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_377 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 377)) =
        ((leafRunsFast 377).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 377 = leafB_377 := rfl
  have hruns : leafRunsFast 377 = leafRuns_377 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_377 2048 _ _ _ _ _ leafRuns_377 leafB_ok_377 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_378 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 378)) =
        ((leafRunsFast 378).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 378 = leafB_378 := rfl
  have hruns : leafRunsFast 378 = leafRuns_378 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_378 2048 _ _ _ _ _ leafRuns_378 leafB_ok_378 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_379 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 379)) =
        ((leafRunsFast 379).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 379 = leafB_379 := rfl
  have hruns : leafRunsFast 379 = leafRuns_379 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_379 2048 _ _ _ _ _ leafRuns_379 leafB_ok_379 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_380 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 380)) =
        ((leafRunsFast 380).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 380 = leafB_380 := rfl
  have hruns : leafRunsFast 380 = leafRuns_380 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_380 2048 _ _ _ _ _ leafRuns_380 leafB_ok_380 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_381 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 381)) =
        ((leafRunsFast 381).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 381 = leafB_381 := rfl
  have hruns : leafRunsFast 381 = leafRuns_381 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_381 2048 _ _ _ _ _ leafRuns_381 leafB_ok_381 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_382 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 382)) =
        ((leafRunsFast 382).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 382 = leafB_382 := rfl
  have hruns : leafRunsFast 382 = leafRuns_382 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_382 2048 _ _ _ _ _ leafRuns_382 leafB_ok_382 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_383 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 383)) =
        ((leafRunsFast 383).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 383 = leafB_383 := rfl
  have hruns : leafRunsFast 383 = leafRuns_383 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_383 2048 _ _ _ _ _ leafRuns_383 leafB_ok_383 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_384 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 384)) =
        ((leafRunsFast 384).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 384 = leafB_384 := rfl
  have hruns : leafRunsFast 384 = leafRuns_384 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_384 2048 _ _ _ _ _ leafRuns_384 leafB_ok_384 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_385 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 385)) =
        ((leafRunsFast 385).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 385 = leafB_385 := rfl
  have hruns : leafRunsFast 385 = leafRuns_385 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_385 2048 _ _ _ _ _ leafRuns_385 leafB_ok_385 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_386 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 386)) =
        ((leafRunsFast 386).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 386 = leafB_386 := rfl
  have hruns : leafRunsFast 386 = leafRuns_386 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_386 2048 _ _ _ _ _ leafRuns_386 leafB_ok_386 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_387 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 387)) =
        ((leafRunsFast 387).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 387 = leafB_387 := rfl
  have hruns : leafRunsFast 387 = leafRuns_387 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_387 2048 _ _ _ _ _ leafRuns_387 leafB_ok_387 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_388 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 388)) =
        ((leafRunsFast 388).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 388 = leafB_388 := rfl
  have hruns : leafRunsFast 388 = leafRuns_388 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_388 2048 _ _ _ _ _ leafRuns_388 leafB_ok_388 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_389 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 389)) =
        ((leafRunsFast 389).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 389 = leafB_389 := rfl
  have hruns : leafRunsFast 389 = leafRuns_389 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_389 2048 _ _ _ _ _ leafRuns_389 leafB_ok_389 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_390 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 390)) =
        ((leafRunsFast 390).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 390 = leafB_390 := rfl
  have hruns : leafRunsFast 390 = leafRuns_390 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_390 2048 _ _ _ _ _ leafRuns_390 leafB_ok_390 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_391 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 391)) =
        ((leafRunsFast 391).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 391 = leafB_391 := rfl
  have hruns : leafRunsFast 391 = leafRuns_391 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_391 2048 _ _ _ _ _ leafRuns_391 leafB_ok_391 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_392 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 392)) =
        ((leafRunsFast 392).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 392 = leafB_392 := rfl
  have hruns : leafRunsFast 392 = leafRuns_392 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_392 2048 _ _ _ _ _ leafRuns_392 leafB_ok_392 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_393 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 393)) =
        ((leafRunsFast 393).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 393 = leafB_393 := rfl
  have hruns : leafRunsFast 393 = leafRuns_393 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_393 2048 _ _ _ _ _ leafRuns_393 leafB_ok_393 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_394 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 394)) =
        ((leafRunsFast 394).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 394 = leafB_394 := rfl
  have hruns : leafRunsFast 394 = leafRuns_394 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_394 2048 _ _ _ _ _ leafRuns_394 leafB_ok_394 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_395 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 395)) =
        ((leafRunsFast 395).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 395 = leafB_395 := rfl
  have hruns : leafRunsFast 395 = leafRuns_395 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_395 2048 _ _ _ _ _ leafRuns_395 leafB_ok_395 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_396 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 396)) =
        ((leafRunsFast 396).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 396 = leafB_396 := rfl
  have hruns : leafRunsFast 396 = leafRuns_396 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_396 2048 _ _ _ _ _ leafRuns_396 leafB_ok_396 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_397 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 397)) =
        ((leafRunsFast 397).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 397 = leafB_397 := rfl
  have hruns : leafRunsFast 397 = leafRuns_397 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_397 2048 _ _ _ _ _ leafRuns_397 leafB_ok_397 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_398 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 398)) =
        ((leafRunsFast 398).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 398 = leafB_398 := rfl
  have hruns : leafRunsFast 398 = leafRuns_398 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_398 2048 _ _ _ _ _ leafRuns_398 leafB_ok_398 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_399 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 399)) =
        ((leafRunsFast 399).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 399 = leafB_399 := rfl
  have hruns : leafRunsFast 399 = leafRuns_399 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_399 2048 _ _ _ _ _ leafRuns_399 leafB_ok_399 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_400 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 400)) =
        ((leafRunsFast 400).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 400 = leafB_400 := rfl
  have hruns : leafRunsFast 400 = leafRuns_400 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_400 2048 _ _ _ _ _ leafRuns_400 leafB_ok_400 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_401 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 401)) =
        ((leafRunsFast 401).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 401 = leafB_401 := rfl
  have hruns : leafRunsFast 401 = leafRuns_401 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_401 2048 _ _ _ _ _ leafRuns_401 leafB_ok_401 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_402 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 402)) =
        ((leafRunsFast 402).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 402 = leafB_402 := rfl
  have hruns : leafRunsFast 402 = leafRuns_402 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_402 2048 _ _ _ _ _ leafRuns_402 leafB_ok_402 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_403 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 403)) =
        ((leafRunsFast 403).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 403 = leafB_403 := rfl
  have hruns : leafRunsFast 403 = leafRuns_403 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_403 2048 _ _ _ _ _ leafRuns_403 leafB_ok_403 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_404 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 404)) =
        ((leafRunsFast 404).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 404 = leafB_404 := rfl
  have hruns : leafRunsFast 404 = leafRuns_404 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_404 2048 _ _ _ _ _ leafRuns_404 leafB_ok_404 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_405 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 405)) =
        ((leafRunsFast 405).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 405 = leafB_405 := rfl
  have hruns : leafRunsFast 405 = leafRuns_405 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_405 2048 _ _ _ _ _ leafRuns_405 leafB_ok_405 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_406 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 406)) =
        ((leafRunsFast 406).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 406 = leafB_406 := rfl
  have hruns : leafRunsFast 406 = leafRuns_406 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_406 2048 _ _ _ _ _ leafRuns_406 leafB_ok_406 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_407 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 407)) =
        ((leafRunsFast 407).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 407 = leafB_407 := rfl
  have hruns : leafRunsFast 407 = leafRuns_407 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_407 2048 _ _ _ _ _ leafRuns_407 leafB_ok_407 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_408 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 408)) =
        ((leafRunsFast 408).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 408 = leafB_408 := rfl
  have hruns : leafRunsFast 408 = leafRuns_408 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_408 2048 _ _ _ _ _ leafRuns_408 leafB_ok_408 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_409 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 409)) =
        ((leafRunsFast 409).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 409 = leafB_409 := rfl
  have hruns : leafRunsFast 409 = leafRuns_409 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_409 2048 _ _ _ _ _ leafRuns_409 leafB_ok_409 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_410 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 410)) =
        ((leafRunsFast 410).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 410 = leafB_410 := rfl
  have hruns : leafRunsFast 410 = leafRuns_410 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_410 2048 _ _ _ _ _ leafRuns_410 leafB_ok_410 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_411 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 411)) =
        ((leafRunsFast 411).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 411 = leafB_411 := rfl
  have hruns : leafRunsFast 411 = leafRuns_411 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_411 2048 _ _ _ _ _ leafRuns_411 leafB_ok_411 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_412 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 412)) =
        ((leafRunsFast 412).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 412 = leafB_412 := rfl
  have hruns : leafRunsFast 412 = leafRuns_412 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_412 2048 _ _ _ _ _ leafRuns_412 leafB_ok_412 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_413 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 413)) =
        ((leafRunsFast 413).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 413 = leafB_413 := rfl
  have hruns : leafRunsFast 413 = leafRuns_413 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_413 2048 _ _ _ _ _ leafRuns_413 leafB_ok_413 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_414 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 414)) =
        ((leafRunsFast 414).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 414 = leafB_414 := rfl
  have hruns : leafRunsFast 414 = leafRuns_414 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_414 2048 _ _ _ _ _ leafRuns_414 leafB_ok_414 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_415 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 415)) =
        ((leafRunsFast 415).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 415 = leafB_415 := rfl
  have hruns : leafRunsFast 415 = leafRuns_415 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_415 2048 _ _ _ _ _ leafRuns_415 leafB_ok_415 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_416 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 416)) =
        ((leafRunsFast 416).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 416 = leafB_416 := rfl
  have hruns : leafRunsFast 416 = leafRuns_416 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_416 2048 _ _ _ _ _ leafRuns_416 leafB_ok_416 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_417 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 417)) =
        ((leafRunsFast 417).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 417 = leafB_417 := rfl
  have hruns : leafRunsFast 417 = leafRuns_417 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_417 2048 _ _ _ _ _ leafRuns_417 leafB_ok_417 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_418 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 418)) =
        ((leafRunsFast 418).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 418 = leafB_418 := rfl
  have hruns : leafRunsFast 418 = leafRuns_418 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_418 2048 _ _ _ _ _ leafRuns_418 leafB_ok_418 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_419 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 419)) =
        ((leafRunsFast 419).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 419 = leafB_419 := rfl
  have hruns : leafRunsFast 419 = leafRuns_419 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_419 2048 _ _ _ _ _ leafRuns_419 leafB_ok_419 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_420 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 420)) =
        ((leafRunsFast 420).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 420 = leafB_420 := rfl
  have hruns : leafRunsFast 420 = leafRuns_420 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_420 2048 _ _ _ _ _ leafRuns_420 leafB_ok_420 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_421 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 421)) =
        ((leafRunsFast 421).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 421 = leafB_421 := rfl
  have hruns : leafRunsFast 421 = leafRuns_421 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_421 2048 _ _ _ _ _ leafRuns_421 leafB_ok_421 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_422 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 422)) =
        ((leafRunsFast 422).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 422 = leafB_422 := rfl
  have hruns : leafRunsFast 422 = leafRuns_422 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_422 2048 _ _ _ _ _ leafRuns_422 leafB_ok_422 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_423 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 423)) =
        ((leafRunsFast 423).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 423 = leafB_423 := rfl
  have hruns : leafRunsFast 423 = leafRuns_423 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_423 2048 _ _ _ _ _ leafRuns_423 leafB_ok_423 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_424 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 424)) =
        ((leafRunsFast 424).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 424 = leafB_424 := rfl
  have hruns : leafRunsFast 424 = leafRuns_424 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_424 2048 _ _ _ _ _ leafRuns_424 leafB_ok_424 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_425 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 425)) =
        ((leafRunsFast 425).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 425 = leafB_425 := rfl
  have hruns : leafRunsFast 425 = leafRuns_425 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_425 2048 _ _ _ _ _ leafRuns_425 leafB_ok_425 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_426 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 426)) =
        ((leafRunsFast 426).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 426 = leafB_426 := rfl
  have hruns : leafRunsFast 426 = leafRuns_426 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_426 2048 _ _ _ _ _ leafRuns_426 leafB_ok_426 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_427 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 427)) =
        ((leafRunsFast 427).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 427 = leafB_427 := rfl
  have hruns : leafRunsFast 427 = leafRuns_427 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_427 2048 _ _ _ _ _ leafRuns_427 leafB_ok_427 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_428 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 428)) =
        ((leafRunsFast 428).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 428 = leafB_428 := rfl
  have hruns : leafRunsFast 428 = leafRuns_428 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_428 2048 _ _ _ _ _ leafRuns_428 leafB_ok_428 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_429 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 429)) =
        ((leafRunsFast 429).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 429 = leafB_429 := rfl
  have hruns : leafRunsFast 429 = leafRuns_429 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_429 2048 _ _ _ _ _ leafRuns_429 leafB_ok_429 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_430 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 430)) =
        ((leafRunsFast 430).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 430 = leafB_430 := rfl
  have hruns : leafRunsFast 430 = leafRuns_430 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_430 2048 _ _ _ _ _ leafRuns_430 leafB_ok_430 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_431 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 431)) =
        ((leafRunsFast 431).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 431 = leafB_431 := rfl
  have hruns : leafRunsFast 431 = leafRuns_431 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_431 2048 _ _ _ _ _ leafRuns_431 leafB_ok_431 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_432 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 432)) =
        ((leafRunsFast 432).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 432 = leafB_432 := rfl
  have hruns : leafRunsFast 432 = leafRuns_432 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_432 2048 _ _ _ _ _ leafRuns_432 leafB_ok_432 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_433 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 433)) =
        ((leafRunsFast 433).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 433 = leafB_433 := rfl
  have hruns : leafRunsFast 433 = leafRuns_433 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_433 2048 _ _ _ _ _ leafRuns_433 leafB_ok_433 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_434 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 434)) =
        ((leafRunsFast 434).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 434 = leafB_434 := rfl
  have hruns : leafRunsFast 434 = leafRuns_434 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_434 2048 _ _ _ _ _ leafRuns_434 leafB_ok_434 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_435 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 435)) =
        ((leafRunsFast 435).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 435 = leafB_435 := rfl
  have hruns : leafRunsFast 435 = leafRuns_435 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_435 2048 _ _ _ _ _ leafRuns_435 leafB_ok_435 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_436 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 436)) =
        ((leafRunsFast 436).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 436 = leafB_436 := rfl
  have hruns : leafRunsFast 436 = leafRuns_436 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_436 2048 _ _ _ _ _ leafRuns_436 leafB_ok_436 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_437 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 437)) =
        ((leafRunsFast 437).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 437 = leafB_437 := rfl
  have hruns : leafRunsFast 437 = leafRuns_437 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_437 2048 _ _ _ _ _ leafRuns_437 leafB_ok_437 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_438 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 438)) =
        ((leafRunsFast 438).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 438 = leafB_438 := rfl
  have hruns : leafRunsFast 438 = leafRuns_438 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_438 2048 _ _ _ _ _ leafRuns_438 leafB_ok_438 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_439 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 439)) =
        ((leafRunsFast 439).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 439 = leafB_439 := rfl
  have hruns : leafRunsFast 439 = leafRuns_439 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_439 2048 _ _ _ _ _ leafRuns_439 leafB_ok_439 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_440 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 440)) =
        ((leafRunsFast 440).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 440 = leafB_440 := rfl
  have hruns : leafRunsFast 440 = leafRuns_440 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_440 2048 _ _ _ _ _ leafRuns_440 leafB_ok_440 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_441 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 441)) =
        ((leafRunsFast 441).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 441 = leafB_441 := rfl
  have hruns : leafRunsFast 441 = leafRuns_441 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_441 2048 _ _ _ _ _ leafRuns_441 leafB_ok_441 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_442 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 442)) =
        ((leafRunsFast 442).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 442 = leafB_442 := rfl
  have hruns : leafRunsFast 442 = leafRuns_442 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_442 2048 _ _ _ _ _ leafRuns_442 leafB_ok_442 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_443 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 443)) =
        ((leafRunsFast 443).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 443 = leafB_443 := rfl
  have hruns : leafRunsFast 443 = leafRuns_443 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_443 2048 _ _ _ _ _ leafRuns_443 leafB_ok_443 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_444 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 444)) =
        ((leafRunsFast 444).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 444 = leafB_444 := rfl
  have hruns : leafRunsFast 444 = leafRuns_444 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_444 2048 _ _ _ _ _ leafRuns_444 leafB_ok_444 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_445 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 445)) =
        ((leafRunsFast 445).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 445 = leafB_445 := rfl
  have hruns : leafRunsFast 445 = leafRuns_445 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_445 2048 _ _ _ _ _ leafRuns_445 leafB_ok_445 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_446 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 446)) =
        ((leafRunsFast 446).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 446 = leafB_446 := rfl
  have hruns : leafRunsFast 446 = leafRuns_446 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_446 2048 _ _ _ _ _ leafRuns_446 leafB_ok_446 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_447 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 447)) =
        ((leafRunsFast 447).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 447 = leafB_447 := rfl
  have hruns : leafRunsFast 447 = leafRuns_447 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_447 2048 _ _ _ _ _ leafRuns_447 leafB_ok_447 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_448 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 448)) =
        ((leafRunsFast 448).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 448 = leafB_448 := rfl
  have hruns : leafRunsFast 448 = leafRuns_448 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_448 2048 _ _ _ _ _ leafRuns_448 leafB_ok_448 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_449 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 449)) =
        ((leafRunsFast 449).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 449 = leafB_449 := rfl
  have hruns : leafRunsFast 449 = leafRuns_449 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_449 2048 _ _ _ _ _ leafRuns_449 leafB_ok_449 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_450 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 450)) =
        ((leafRunsFast 450).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 450 = leafB_450 := rfl
  have hruns : leafRunsFast 450 = leafRuns_450 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_450 2048 _ _ _ _ _ leafRuns_450 leafB_ok_450 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_451 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 451)) =
        ((leafRunsFast 451).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 451 = leafB_451 := rfl
  have hruns : leafRunsFast 451 = leafRuns_451 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_451 2048 _ _ _ _ _ leafRuns_451 leafB_ok_451 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_452 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 452)) =
        ((leafRunsFast 452).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 452 = leafB_452 := rfl
  have hruns : leafRunsFast 452 = leafRuns_452 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_452 2048 _ _ _ _ _ leafRuns_452 leafB_ok_452 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_453 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 453)) =
        ((leafRunsFast 453).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 453 = leafB_453 := rfl
  have hruns : leafRunsFast 453 = leafRuns_453 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_453 2048 _ _ _ _ _ leafRuns_453 leafB_ok_453 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_454 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 454)) =
        ((leafRunsFast 454).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 454 = leafB_454 := rfl
  have hruns : leafRunsFast 454 = leafRuns_454 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_454 2048 _ _ _ _ _ leafRuns_454 leafB_ok_454 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_455 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 455)) =
        ((leafRunsFast 455).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 455 = leafB_455 := rfl
  have hruns : leafRunsFast 455 = leafRuns_455 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_455 2048 _ _ _ _ _ leafRuns_455 leafB_ok_455 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_456 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 456)) =
        ((leafRunsFast 456).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 456 = leafB_456 := rfl
  have hruns : leafRunsFast 456 = leafRuns_456 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_456 2048 _ _ _ _ _ leafRuns_456 leafB_ok_456 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_457 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 457)) =
        ((leafRunsFast 457).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 457 = leafB_457 := rfl
  have hruns : leafRunsFast 457 = leafRuns_457 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_457 2048 _ _ _ _ _ leafRuns_457 leafB_ok_457 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_458 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 458)) =
        ((leafRunsFast 458).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 458 = leafB_458 := rfl
  have hruns : leafRunsFast 458 = leafRuns_458 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_458 2048 _ _ _ _ _ leafRuns_458 leafB_ok_458 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_459 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 459)) =
        ((leafRunsFast 459).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 459 = leafB_459 := rfl
  have hruns : leafRunsFast 459 = leafRuns_459 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_459 2048 _ _ _ _ _ leafRuns_459 leafB_ok_459 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_460 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 460)) =
        ((leafRunsFast 460).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 460 = leafB_460 := rfl
  have hruns : leafRunsFast 460 = leafRuns_460 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_460 2048 _ _ _ _ _ leafRuns_460 leafB_ok_460 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_461 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 461)) =
        ((leafRunsFast 461).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 461 = leafB_461 := rfl
  have hruns : leafRunsFast 461 = leafRuns_461 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_461 2048 _ _ _ _ _ leafRuns_461 leafB_ok_461 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_462 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 462)) =
        ((leafRunsFast 462).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 462 = leafB_462 := rfl
  have hruns : leafRunsFast 462 = leafRuns_462 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_462 2048 _ _ _ _ _ leafRuns_462 leafB_ok_462 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_463 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 463)) =
        ((leafRunsFast 463).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 463 = leafB_463 := rfl
  have hruns : leafRunsFast 463 = leafRuns_463 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_463 2048 _ _ _ _ _ leafRuns_463 leafB_ok_463 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_464 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 464)) =
        ((leafRunsFast 464).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 464 = leafB_464 := rfl
  have hruns : leafRunsFast 464 = leafRuns_464 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_464 2048 _ _ _ _ _ leafRuns_464 leafB_ok_464 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_465 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 465)) =
        ((leafRunsFast 465).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 465 = leafB_465 := rfl
  have hruns : leafRunsFast 465 = leafRuns_465 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_465 2048 _ _ _ _ _ leafRuns_465 leafB_ok_465 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_466 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 466)) =
        ((leafRunsFast 466).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 466 = leafB_466 := rfl
  have hruns : leafRunsFast 466 = leafRuns_466 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_466 2048 _ _ _ _ _ leafRuns_466 leafB_ok_466 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_467 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 467)) =
        ((leafRunsFast 467).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 467 = leafB_467 := rfl
  have hruns : leafRunsFast 467 = leafRuns_467 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_467 2048 _ _ _ _ _ leafRuns_467 leafB_ok_467 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_468 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 468)) =
        ((leafRunsFast 468).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 468 = leafB_468 := rfl
  have hruns : leafRunsFast 468 = leafRuns_468 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_468 2048 _ _ _ _ _ leafRuns_468 leafB_ok_468 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_469 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 469)) =
        ((leafRunsFast 469).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 469 = leafB_469 := rfl
  have hruns : leafRunsFast 469 = leafRuns_469 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_469 2048 _ _ _ _ _ leafRuns_469 leafB_ok_469 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_470 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 470)) =
        ((leafRunsFast 470).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 470 = leafB_470 := rfl
  have hruns : leafRunsFast 470 = leafRuns_470 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_470 2048 _ _ _ _ _ leafRuns_470 leafB_ok_470 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_471 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 471)) =
        ((leafRunsFast 471).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 471 = leafB_471 := rfl
  have hruns : leafRunsFast 471 = leafRuns_471 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_471 2048 _ _ _ _ _ leafRuns_471 leafB_ok_471 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_472 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 472)) =
        ((leafRunsFast 472).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 472 = leafB_472 := rfl
  have hruns : leafRunsFast 472 = leafRuns_472 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_472 2048 _ _ _ _ _ leafRuns_472 leafB_ok_472 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_473 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 473)) =
        ((leafRunsFast 473).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 473 = leafB_473 := rfl
  have hruns : leafRunsFast 473 = leafRuns_473 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_473 2048 _ _ _ _ _ leafRuns_473 leafB_ok_473 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_474 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 474)) =
        ((leafRunsFast 474).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 474 = leafB_474 := rfl
  have hruns : leafRunsFast 474 = leafRuns_474 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_474 2048 _ _ _ _ _ leafRuns_474 leafB_ok_474 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_475 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 475)) =
        ((leafRunsFast 475).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 475 = leafB_475 := rfl
  have hruns : leafRunsFast 475 = leafRuns_475 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_475 2048 _ _ _ _ _ leafRuns_475 leafB_ok_475 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_476 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 476)) =
        ((leafRunsFast 476).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 476 = leafB_476 := rfl
  have hruns : leafRunsFast 476 = leafRuns_476 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_476 2048 _ _ _ _ _ leafRuns_476 leafB_ok_476 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_477 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 477)) =
        ((leafRunsFast 477).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 477 = leafB_477 := rfl
  have hruns : leafRunsFast 477 = leafRuns_477 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_477 2048 _ _ _ _ _ leafRuns_477 leafB_ok_477 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_478 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 478)) =
        ((leafRunsFast 478).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 478 = leafB_478 := rfl
  have hruns : leafRunsFast 478 = leafRuns_478 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_478 2048 _ _ _ _ _ leafRuns_478 leafB_ok_478 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_479 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 479)) =
        ((leafRunsFast 479).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 479 = leafB_479 := rfl
  have hruns : leafRunsFast 479 = leafRuns_479 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_479 2048 _ _ _ _ _ leafRuns_479 leafB_ok_479 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_480 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 480)) =
        ((leafRunsFast 480).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 480 = leafB_480 := rfl
  have hruns : leafRunsFast 480 = leafRuns_480 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_480 2048 _ _ _ _ _ leafRuns_480 leafB_ok_480 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_481 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 481)) =
        ((leafRunsFast 481).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 481 = leafB_481 := rfl
  have hruns : leafRunsFast 481 = leafRuns_481 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_481 2048 _ _ _ _ _ leafRuns_481 leafB_ok_481 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_482 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 482)) =
        ((leafRunsFast 482).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 482 = leafB_482 := rfl
  have hruns : leafRunsFast 482 = leafRuns_482 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_482 2048 _ _ _ _ _ leafRuns_482 leafB_ok_482 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_483 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 483)) =
        ((leafRunsFast 483).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 483 = leafB_483 := rfl
  have hruns : leafRunsFast 483 = leafRuns_483 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_483 2048 _ _ _ _ _ leafRuns_483 leafB_ok_483 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_484 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 484)) =
        ((leafRunsFast 484).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 484 = leafB_484 := rfl
  have hruns : leafRunsFast 484 = leafRuns_484 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_484 2048 _ _ _ _ _ leafRuns_484 leafB_ok_484 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_485 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 485)) =
        ((leafRunsFast 485).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 485 = leafB_485 := rfl
  have hruns : leafRunsFast 485 = leafRuns_485 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_485 2048 _ _ _ _ _ leafRuns_485 leafB_ok_485 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_486 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 486)) =
        ((leafRunsFast 486).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 486 = leafB_486 := rfl
  have hruns : leafRunsFast 486 = leafRuns_486 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_486 2048 _ _ _ _ _ leafRuns_486 leafB_ok_486 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_487 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 487)) =
        ((leafRunsFast 487).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 487 = leafB_487 := rfl
  have hruns : leafRunsFast 487 = leafRuns_487 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_487 2048 _ _ _ _ _ leafRuns_487 leafB_ok_487 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_488 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 488)) =
        ((leafRunsFast 488).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 488 = leafB_488 := rfl
  have hruns : leafRunsFast 488 = leafRuns_488 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_488 2048 _ _ _ _ _ leafRuns_488 leafB_ok_488 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_489 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 489)) =
        ((leafRunsFast 489).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 489 = leafB_489 := rfl
  have hruns : leafRunsFast 489 = leafRuns_489 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_489 2048 _ _ _ _ _ leafRuns_489 leafB_ok_489 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_490 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 490)) =
        ((leafRunsFast 490).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 490 = leafB_490 := rfl
  have hruns : leafRunsFast 490 = leafRuns_490 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_490 2048 _ _ _ _ _ leafRuns_490 leafB_ok_490 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_491 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 491)) =
        ((leafRunsFast 491).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 491 = leafB_491 := rfl
  have hruns : leafRunsFast 491 = leafRuns_491 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_491 2048 _ _ _ _ _ leafRuns_491 leafB_ok_491 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_492 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 492)) =
        ((leafRunsFast 492).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 492 = leafB_492 := rfl
  have hruns : leafRunsFast 492 = leafRuns_492 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_492 2048 _ _ _ _ _ leafRuns_492 leafB_ok_492 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_493 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 493)) =
        ((leafRunsFast 493).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 493 = leafB_493 := rfl
  have hruns : leafRunsFast 493 = leafRuns_493 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_493 2048 _ _ _ _ _ leafRuns_493 leafB_ok_493 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_494 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 494)) =
        ((leafRunsFast 494).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 494 = leafB_494 := rfl
  have hruns : leafRunsFast 494 = leafRuns_494 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_494 2048 _ _ _ _ _ leafRuns_494 leafB_ok_494 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_495 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 495)) =
        ((leafRunsFast 495).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 495 = leafB_495 := rfl
  have hruns : leafRunsFast 495 = leafRuns_495 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_495 2048 _ _ _ _ _ leafRuns_495 leafB_ok_495 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_496 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 496)) =
        ((leafRunsFast 496).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 496 = leafB_496 := rfl
  have hruns : leafRunsFast 496 = leafRuns_496 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_496 2048 _ _ _ _ _ leafRuns_496 leafB_ok_496 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_497 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 497)) =
        ((leafRunsFast 497).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 497 = leafB_497 := rfl
  have hruns : leafRunsFast 497 = leafRuns_497 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_497 2048 _ _ _ _ _ leafRuns_497 leafB_ok_497 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_498 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 498)) =
        ((leafRunsFast 498).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 498 = leafB_498 := rfl
  have hruns : leafRunsFast 498 = leafRuns_498 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_498 2048 _ _ _ _ _ leafRuns_498 leafB_ok_498 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_499 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 499)) =
        ((leafRunsFast 499).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 499 = leafB_499 := rfl
  have hruns : leafRunsFast 499 = leafRuns_499 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_499 2048 _ _ _ _ _ leafRuns_499 leafB_ok_499 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_500 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 500)) =
        ((leafRunsFast 500).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 500 = leafB_500 := rfl
  have hruns : leafRunsFast 500 = leafRuns_500 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_500 2048 _ _ _ _ _ leafRuns_500 leafB_ok_500 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_501 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 501)) =
        ((leafRunsFast 501).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 501 = leafB_501 := rfl
  have hruns : leafRunsFast 501 = leafRuns_501 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_501 2048 _ _ _ _ _ leafRuns_501 leafB_ok_501 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_502 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 502)) =
        ((leafRunsFast 502).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 502 = leafB_502 := rfl
  have hruns : leafRunsFast 502 = leafRuns_502 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_502 2048 _ _ _ _ _ leafRuns_502 leafB_ok_502 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_503 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 503)) =
        ((leafRunsFast 503).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 503 = leafB_503 := rfl
  have hruns : leafRunsFast 503 = leafRuns_503 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_503 2048 _ _ _ _ _ leafRuns_503 leafB_ok_503 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_504 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 504)) =
        ((leafRunsFast 504).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 504 = leafB_504 := rfl
  have hruns : leafRunsFast 504 = leafRuns_504 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_504 2048 _ _ _ _ _ leafRuns_504 leafB_ok_504 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_505 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 505)) =
        ((leafRunsFast 505).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 505 = leafB_505 := rfl
  have hruns : leafRunsFast 505 = leafRuns_505 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_505 2048 _ _ _ _ _ leafRuns_505 leafB_ok_505 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_506 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 506)) =
        ((leafRunsFast 506).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 506 = leafB_506 := rfl
  have hruns : leafRunsFast 506 = leafRuns_506 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_506 2048 _ _ _ _ _ leafRuns_506 leafB_ok_506 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_507 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 507)) =
        ((leafRunsFast 507).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 507 = leafB_507 := rfl
  have hruns : leafRunsFast 507 = leafRuns_507 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_507 2048 _ _ _ _ _ leafRuns_507 leafB_ok_507 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_508 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 508)) =
        ((leafRunsFast 508).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 508 = leafB_508 := rfl
  have hruns : leafRunsFast 508 = leafRuns_508 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_508 2048 _ _ _ _ _ leafRuns_508 leafB_ok_508 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_509 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 509)) =
        ((leafRunsFast 509).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 509 = leafB_509 := rfl
  have hruns : leafRunsFast 509 = leafRuns_509 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_509 2048 _ _ _ _ _ leafRuns_509 leafB_ok_509 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_510 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 510)) =
        ((leafRunsFast 510).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 510 = leafB_510 := rfl
  have hruns : leafRunsFast 510 = leafRuns_510 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_510 2048 _ _ _ _ _ leafRuns_510 leafB_ok_510 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_511 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 511)) =
        ((leafRunsFast 511).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 511 = leafB_511 := rfl
  have hruns : leafRunsFast 511 = leafRuns_511 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_511 2048 _ _ _ _ _ leafRuns_511 leafB_ok_511 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_512 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 512)) =
        ((leafRunsFast 512).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 512 = leafB_512 := rfl
  have hruns : leafRunsFast 512 = leafRuns_512 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_512 2048 _ _ _ _ _ leafRuns_512 leafB_ok_512 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_513 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 513)) =
        ((leafRunsFast 513).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 513 = leafB_513 := rfl
  have hruns : leafRunsFast 513 = leafRuns_513 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_513 2048 _ _ _ _ _ leafRuns_513 leafB_ok_513 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_514 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 514)) =
        ((leafRunsFast 514).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 514 = leafB_514 := rfl
  have hruns : leafRunsFast 514 = leafRuns_514 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_514 2048 _ _ _ _ _ leafRuns_514 leafB_ok_514 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_515 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 515)) =
        ((leafRunsFast 515).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 515 = leafB_515 := rfl
  have hruns : leafRunsFast 515 = leafRuns_515 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_515 2048 _ _ _ _ _ leafRuns_515 leafB_ok_515 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_516 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 516)) =
        ((leafRunsFast 516).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 516 = leafB_516 := rfl
  have hruns : leafRunsFast 516 = leafRuns_516 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_516 2048 _ _ _ _ _ leafRuns_516 leafB_ok_516 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_517 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 517)) =
        ((leafRunsFast 517).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 517 = leafB_517 := rfl
  have hruns : leafRunsFast 517 = leafRuns_517 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_517 2048 _ _ _ _ _ leafRuns_517 leafB_ok_517 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_518 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 518)) =
        ((leafRunsFast 518).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 518 = leafB_518 := rfl
  have hruns : leafRunsFast 518 = leafRuns_518 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_518 2048 _ _ _ _ _ leafRuns_518 leafB_ok_518 g hmono hX hY Φm Φc Φa Φd

theorem geomGroup2_active (idx : ℕ) (hlo : 346 ≤ idx) (hhi : idx < 519) :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB idx)) =
        ((leafRunsFast idx).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  if hlt : idx < 432 then
    if hlt : idx < 389 then
      if hlt : idx < 367 then
        if hlt : idx < 356 then
          if hlt : idx < 351 then
            if hlt : idx < 348 then
              if hlt : idx < 347 then
                have h : idx = 346 := by omega
                subst h; exact hleaf_346
              else
                have h : idx = 347 := by omega
                subst h; exact hleaf_347
            else
              if hlt : idx < 349 then
                have h : idx = 348 := by omega
                subst h; exact hleaf_348
              else
                if hlt : idx < 350 then
                  have h : idx = 349 := by omega
                  subst h; exact hleaf_349
                else
                  have h : idx = 350 := by omega
                  subst h; exact hleaf_350
          else
            if hlt : idx < 353 then
              if hlt : idx < 352 then
                have h : idx = 351 := by omega
                subst h; exact hleaf_351
              else
                have h : idx = 352 := by omega
                subst h; exact hleaf_352
            else
              if hlt : idx < 354 then
                have h : idx = 353 := by omega
                subst h; exact hleaf_353
              else
                if hlt : idx < 355 then
                  have h : idx = 354 := by omega
                  subst h; exact hleaf_354
                else
                  have h : idx = 355 := by omega
                  subst h; exact hleaf_355
        else
          if hlt : idx < 361 then
            if hlt : idx < 358 then
              if hlt : idx < 357 then
                have h : idx = 356 := by omega
                subst h; exact hleaf_356
              else
                have h : idx = 357 := by omega
                subst h; exact hleaf_357
            else
              if hlt : idx < 359 then
                have h : idx = 358 := by omega
                subst h; exact hleaf_358
              else
                if hlt : idx < 360 then
                  have h : idx = 359 := by omega
                  subst h; exact hleaf_359
                else
                  have h : idx = 360 := by omega
                  subst h; exact hleaf_360
          else
            if hlt : idx < 364 then
              if hlt : idx < 362 then
                have h : idx = 361 := by omega
                subst h; exact hleaf_361
              else
                if hlt : idx < 363 then
                  have h : idx = 362 := by omega
                  subst h; exact hleaf_362
                else
                  have h : idx = 363 := by omega
                  subst h; exact hleaf_363
            else
              if hlt : idx < 365 then
                have h : idx = 364 := by omega
                subst h; exact hleaf_364
              else
                if hlt : idx < 366 then
                  have h : idx = 365 := by omega
                  subst h; exact hleaf_365
                else
                  have h : idx = 366 := by omega
                  subst h; exact hleaf_366
      else
        if hlt : idx < 378 then
          if hlt : idx < 372 then
            if hlt : idx < 369 then
              if hlt : idx < 368 then
                have h : idx = 367 := by omega
                subst h; exact hleaf_367
              else
                have h : idx = 368 := by omega
                subst h; exact hleaf_368
            else
              if hlt : idx < 370 then
                have h : idx = 369 := by omega
                subst h; exact hleaf_369
              else
                if hlt : idx < 371 then
                  have h : idx = 370 := by omega
                  subst h; exact hleaf_370
                else
                  have h : idx = 371 := by omega
                  subst h; exact hleaf_371
          else
            if hlt : idx < 375 then
              if hlt : idx < 373 then
                have h : idx = 372 := by omega
                subst h; exact hleaf_372
              else
                if hlt : idx < 374 then
                  have h : idx = 373 := by omega
                  subst h; exact hleaf_373
                else
                  have h : idx = 374 := by omega
                  subst h; exact hleaf_374
            else
              if hlt : idx < 376 then
                have h : idx = 375 := by omega
                subst h; exact hleaf_375
              else
                if hlt : idx < 377 then
                  have h : idx = 376 := by omega
                  subst h; exact hleaf_376
                else
                  have h : idx = 377 := by omega
                  subst h; exact hleaf_377
        else
          if hlt : idx < 383 then
            if hlt : idx < 380 then
              if hlt : idx < 379 then
                have h : idx = 378 := by omega
                subst h; exact hleaf_378
              else
                have h : idx = 379 := by omega
                subst h; exact hleaf_379
            else
              if hlt : idx < 381 then
                have h : idx = 380 := by omega
                subst h; exact hleaf_380
              else
                if hlt : idx < 382 then
                  have h : idx = 381 := by omega
                  subst h; exact hleaf_381
                else
                  have h : idx = 382 := by omega
                  subst h; exact hleaf_382
          else
            if hlt : idx < 386 then
              if hlt : idx < 384 then
                have h : idx = 383 := by omega
                subst h; exact hleaf_383
              else
                if hlt : idx < 385 then
                  have h : idx = 384 := by omega
                  subst h; exact hleaf_384
                else
                  have h : idx = 385 := by omega
                  subst h; exact hleaf_385
            else
              if hlt : idx < 387 then
                have h : idx = 386 := by omega
                subst h; exact hleaf_386
              else
                if hlt : idx < 388 then
                  have h : idx = 387 := by omega
                  subst h; exact hleaf_387
                else
                  have h : idx = 388 := by omega
                  subst h; exact hleaf_388
    else
      if hlt : idx < 410 then
        if hlt : idx < 399 then
          if hlt : idx < 394 then
            if hlt : idx < 391 then
              if hlt : idx < 390 then
                have h : idx = 389 := by omega
                subst h; exact hleaf_389
              else
                have h : idx = 390 := by omega
                subst h; exact hleaf_390
            else
              if hlt : idx < 392 then
                have h : idx = 391 := by omega
                subst h; exact hleaf_391
              else
                if hlt : idx < 393 then
                  have h : idx = 392 := by omega
                  subst h; exact hleaf_392
                else
                  have h : idx = 393 := by omega
                  subst h; exact hleaf_393
          else
            if hlt : idx < 396 then
              if hlt : idx < 395 then
                have h : idx = 394 := by omega
                subst h; exact hleaf_394
              else
                have h : idx = 395 := by omega
                subst h; exact hleaf_395
            else
              if hlt : idx < 397 then
                have h : idx = 396 := by omega
                subst h; exact hleaf_396
              else
                if hlt : idx < 398 then
                  have h : idx = 397 := by omega
                  subst h; exact hleaf_397
                else
                  have h : idx = 398 := by omega
                  subst h; exact hleaf_398
        else
          if hlt : idx < 404 then
            if hlt : idx < 401 then
              if hlt : idx < 400 then
                have h : idx = 399 := by omega
                subst h; exact hleaf_399
              else
                have h : idx = 400 := by omega
                subst h; exact hleaf_400
            else
              if hlt : idx < 402 then
                have h : idx = 401 := by omega
                subst h; exact hleaf_401
              else
                if hlt : idx < 403 then
                  have h : idx = 402 := by omega
                  subst h; exact hleaf_402
                else
                  have h : idx = 403 := by omega
                  subst h; exact hleaf_403
          else
            if hlt : idx < 407 then
              if hlt : idx < 405 then
                have h : idx = 404 := by omega
                subst h; exact hleaf_404
              else
                if hlt : idx < 406 then
                  have h : idx = 405 := by omega
                  subst h; exact hleaf_405
                else
                  have h : idx = 406 := by omega
                  subst h; exact hleaf_406
            else
              if hlt : idx < 408 then
                have h : idx = 407 := by omega
                subst h; exact hleaf_407
              else
                if hlt : idx < 409 then
                  have h : idx = 408 := by omega
                  subst h; exact hleaf_408
                else
                  have h : idx = 409 := by omega
                  subst h; exact hleaf_409
      else
        if hlt : idx < 421 then
          if hlt : idx < 415 then
            if hlt : idx < 412 then
              if hlt : idx < 411 then
                have h : idx = 410 := by omega
                subst h; exact hleaf_410
              else
                have h : idx = 411 := by omega
                subst h; exact hleaf_411
            else
              if hlt : idx < 413 then
                have h : idx = 412 := by omega
                subst h; exact hleaf_412
              else
                if hlt : idx < 414 then
                  have h : idx = 413 := by omega
                  subst h; exact hleaf_413
                else
                  have h : idx = 414 := by omega
                  subst h; exact hleaf_414
          else
            if hlt : idx < 418 then
              if hlt : idx < 416 then
                have h : idx = 415 := by omega
                subst h; exact hleaf_415
              else
                if hlt : idx < 417 then
                  have h : idx = 416 := by omega
                  subst h; exact hleaf_416
                else
                  have h : idx = 417 := by omega
                  subst h; exact hleaf_417
            else
              if hlt : idx < 419 then
                have h : idx = 418 := by omega
                subst h; exact hleaf_418
              else
                if hlt : idx < 420 then
                  have h : idx = 419 := by omega
                  subst h; exact hleaf_419
                else
                  have h : idx = 420 := by omega
                  subst h; exact hleaf_420
        else
          if hlt : idx < 426 then
            if hlt : idx < 423 then
              if hlt : idx < 422 then
                have h : idx = 421 := by omega
                subst h; exact hleaf_421
              else
                have h : idx = 422 := by omega
                subst h; exact hleaf_422
            else
              if hlt : idx < 424 then
                have h : idx = 423 := by omega
                subst h; exact hleaf_423
              else
                if hlt : idx < 425 then
                  have h : idx = 424 := by omega
                  subst h; exact hleaf_424
                else
                  have h : idx = 425 := by omega
                  subst h; exact hleaf_425
          else
            if hlt : idx < 429 then
              if hlt : idx < 427 then
                have h : idx = 426 := by omega
                subst h; exact hleaf_426
              else
                if hlt : idx < 428 then
                  have h : idx = 427 := by omega
                  subst h; exact hleaf_427
                else
                  have h : idx = 428 := by omega
                  subst h; exact hleaf_428
            else
              if hlt : idx < 430 then
                have h : idx = 429 := by omega
                subst h; exact hleaf_429
              else
                if hlt : idx < 431 then
                  have h : idx = 430 := by omega
                  subst h; exact hleaf_430
                else
                  have h : idx = 431 := by omega
                  subst h; exact hleaf_431
  else
    if hlt : idx < 475 then
      if hlt : idx < 453 then
        if hlt : idx < 442 then
          if hlt : idx < 437 then
            if hlt : idx < 434 then
              if hlt : idx < 433 then
                have h : idx = 432 := by omega
                subst h; exact hleaf_432
              else
                have h : idx = 433 := by omega
                subst h; exact hleaf_433
            else
              if hlt : idx < 435 then
                have h : idx = 434 := by omega
                subst h; exact hleaf_434
              else
                if hlt : idx < 436 then
                  have h : idx = 435 := by omega
                  subst h; exact hleaf_435
                else
                  have h : idx = 436 := by omega
                  subst h; exact hleaf_436
          else
            if hlt : idx < 439 then
              if hlt : idx < 438 then
                have h : idx = 437 := by omega
                subst h; exact hleaf_437
              else
                have h : idx = 438 := by omega
                subst h; exact hleaf_438
            else
              if hlt : idx < 440 then
                have h : idx = 439 := by omega
                subst h; exact hleaf_439
              else
                if hlt : idx < 441 then
                  have h : idx = 440 := by omega
                  subst h; exact hleaf_440
                else
                  have h : idx = 441 := by omega
                  subst h; exact hleaf_441
        else
          if hlt : idx < 447 then
            if hlt : idx < 444 then
              if hlt : idx < 443 then
                have h : idx = 442 := by omega
                subst h; exact hleaf_442
              else
                have h : idx = 443 := by omega
                subst h; exact hleaf_443
            else
              if hlt : idx < 445 then
                have h : idx = 444 := by omega
                subst h; exact hleaf_444
              else
                if hlt : idx < 446 then
                  have h : idx = 445 := by omega
                  subst h; exact hleaf_445
                else
                  have h : idx = 446 := by omega
                  subst h; exact hleaf_446
          else
            if hlt : idx < 450 then
              if hlt : idx < 448 then
                have h : idx = 447 := by omega
                subst h; exact hleaf_447
              else
                if hlt : idx < 449 then
                  have h : idx = 448 := by omega
                  subst h; exact hleaf_448
                else
                  have h : idx = 449 := by omega
                  subst h; exact hleaf_449
            else
              if hlt : idx < 451 then
                have h : idx = 450 := by omega
                subst h; exact hleaf_450
              else
                if hlt : idx < 452 then
                  have h : idx = 451 := by omega
                  subst h; exact hleaf_451
                else
                  have h : idx = 452 := by omega
                  subst h; exact hleaf_452
      else
        if hlt : idx < 464 then
          if hlt : idx < 458 then
            if hlt : idx < 455 then
              if hlt : idx < 454 then
                have h : idx = 453 := by omega
                subst h; exact hleaf_453
              else
                have h : idx = 454 := by omega
                subst h; exact hleaf_454
            else
              if hlt : idx < 456 then
                have h : idx = 455 := by omega
                subst h; exact hleaf_455
              else
                if hlt : idx < 457 then
                  have h : idx = 456 := by omega
                  subst h; exact hleaf_456
                else
                  have h : idx = 457 := by omega
                  subst h; exact hleaf_457
          else
            if hlt : idx < 461 then
              if hlt : idx < 459 then
                have h : idx = 458 := by omega
                subst h; exact hleaf_458
              else
                if hlt : idx < 460 then
                  have h : idx = 459 := by omega
                  subst h; exact hleaf_459
                else
                  have h : idx = 460 := by omega
                  subst h; exact hleaf_460
            else
              if hlt : idx < 462 then
                have h : idx = 461 := by omega
                subst h; exact hleaf_461
              else
                if hlt : idx < 463 then
                  have h : idx = 462 := by omega
                  subst h; exact hleaf_462
                else
                  have h : idx = 463 := by omega
                  subst h; exact hleaf_463
        else
          if hlt : idx < 469 then
            if hlt : idx < 466 then
              if hlt : idx < 465 then
                have h : idx = 464 := by omega
                subst h; exact hleaf_464
              else
                have h : idx = 465 := by omega
                subst h; exact hleaf_465
            else
              if hlt : idx < 467 then
                have h : idx = 466 := by omega
                subst h; exact hleaf_466
              else
                if hlt : idx < 468 then
                  have h : idx = 467 := by omega
                  subst h; exact hleaf_467
                else
                  have h : idx = 468 := by omega
                  subst h; exact hleaf_468
          else
            if hlt : idx < 472 then
              if hlt : idx < 470 then
                have h : idx = 469 := by omega
                subst h; exact hleaf_469
              else
                if hlt : idx < 471 then
                  have h : idx = 470 := by omega
                  subst h; exact hleaf_470
                else
                  have h : idx = 471 := by omega
                  subst h; exact hleaf_471
            else
              if hlt : idx < 473 then
                have h : idx = 472 := by omega
                subst h; exact hleaf_472
              else
                if hlt : idx < 474 then
                  have h : idx = 473 := by omega
                  subst h; exact hleaf_473
                else
                  have h : idx = 474 := by omega
                  subst h; exact hleaf_474
    else
      if hlt : idx < 497 then
        if hlt : idx < 486 then
          if hlt : idx < 480 then
            if hlt : idx < 477 then
              if hlt : idx < 476 then
                have h : idx = 475 := by omega
                subst h; exact hleaf_475
              else
                have h : idx = 476 := by omega
                subst h; exact hleaf_476
            else
              if hlt : idx < 478 then
                have h : idx = 477 := by omega
                subst h; exact hleaf_477
              else
                if hlt : idx < 479 then
                  have h : idx = 478 := by omega
                  subst h; exact hleaf_478
                else
                  have h : idx = 479 := by omega
                  subst h; exact hleaf_479
          else
            if hlt : idx < 483 then
              if hlt : idx < 481 then
                have h : idx = 480 := by omega
                subst h; exact hleaf_480
              else
                if hlt : idx < 482 then
                  have h : idx = 481 := by omega
                  subst h; exact hleaf_481
                else
                  have h : idx = 482 := by omega
                  subst h; exact hleaf_482
            else
              if hlt : idx < 484 then
                have h : idx = 483 := by omega
                subst h; exact hleaf_483
              else
                if hlt : idx < 485 then
                  have h : idx = 484 := by omega
                  subst h; exact hleaf_484
                else
                  have h : idx = 485 := by omega
                  subst h; exact hleaf_485
        else
          if hlt : idx < 491 then
            if hlt : idx < 488 then
              if hlt : idx < 487 then
                have h : idx = 486 := by omega
                subst h; exact hleaf_486
              else
                have h : idx = 487 := by omega
                subst h; exact hleaf_487
            else
              if hlt : idx < 489 then
                have h : idx = 488 := by omega
                subst h; exact hleaf_488
              else
                if hlt : idx < 490 then
                  have h : idx = 489 := by omega
                  subst h; exact hleaf_489
                else
                  have h : idx = 490 := by omega
                  subst h; exact hleaf_490
          else
            if hlt : idx < 494 then
              if hlt : idx < 492 then
                have h : idx = 491 := by omega
                subst h; exact hleaf_491
              else
                if hlt : idx < 493 then
                  have h : idx = 492 := by omega
                  subst h; exact hleaf_492
                else
                  have h : idx = 493 := by omega
                  subst h; exact hleaf_493
            else
              if hlt : idx < 495 then
                have h : idx = 494 := by omega
                subst h; exact hleaf_494
              else
                if hlt : idx < 496 then
                  have h : idx = 495 := by omega
                  subst h; exact hleaf_495
                else
                  have h : idx = 496 := by omega
                  subst h; exact hleaf_496
      else
        if hlt : idx < 508 then
          if hlt : idx < 502 then
            if hlt : idx < 499 then
              if hlt : idx < 498 then
                have h : idx = 497 := by omega
                subst h; exact hleaf_497
              else
                have h : idx = 498 := by omega
                subst h; exact hleaf_498
            else
              if hlt : idx < 500 then
                have h : idx = 499 := by omega
                subst h; exact hleaf_499
              else
                if hlt : idx < 501 then
                  have h : idx = 500 := by omega
                  subst h; exact hleaf_500
                else
                  have h : idx = 501 := by omega
                  subst h; exact hleaf_501
          else
            if hlt : idx < 505 then
              if hlt : idx < 503 then
                have h : idx = 502 := by omega
                subst h; exact hleaf_502
              else
                if hlt : idx < 504 then
                  have h : idx = 503 := by omega
                  subst h; exact hleaf_503
                else
                  have h : idx = 504 := by omega
                  subst h; exact hleaf_504
            else
              if hlt : idx < 506 then
                have h : idx = 505 := by omega
                subst h; exact hleaf_505
              else
                if hlt : idx < 507 then
                  have h : idx = 506 := by omega
                  subst h; exact hleaf_506
                else
                  have h : idx = 507 := by omega
                  subst h; exact hleaf_507
        else
          if hlt : idx < 513 then
            if hlt : idx < 510 then
              if hlt : idx < 509 then
                have h : idx = 508 := by omega
                subst h; exact hleaf_508
              else
                have h : idx = 509 := by omega
                subst h; exact hleaf_509
            else
              if hlt : idx < 511 then
                have h : idx = 510 := by omega
                subst h; exact hleaf_510
              else
                if hlt : idx < 512 then
                  have h : idx = 511 := by omega
                  subst h; exact hleaf_511
                else
                  have h : idx = 512 := by omega
                  subst h; exact hleaf_512
          else
            if hlt : idx < 516 then
              if hlt : idx < 514 then
                have h : idx = 513 := by omega
                subst h; exact hleaf_513
              else
                if hlt : idx < 515 then
                  have h : idx = 514 := by omega
                  subst h; exact hleaf_514
                else
                  have h : idx = 515 := by omega
                  subst h; exact hleaf_515
            else
              if hlt : idx < 517 then
                have h : idx = 516 := by omega
                subst h; exact hleaf_516
              else
                if hlt : idx < 518 then
                  have h : idx = 517 := by omega
                  subst h; exact hleaf_517
                else
                  have h : idx = 518 := by omega
                  subst h; exact hleaf_518

end SquareSite.Upper.Tile4x5
