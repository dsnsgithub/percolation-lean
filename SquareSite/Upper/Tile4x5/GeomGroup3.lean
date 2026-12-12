import SquareSite.Upper.Tile4x5Witness
import SquareSite.Upper.Tile4x5.OrbCode
import SquareSite.Upper.Tile4x5.TreeB
import SquareSite.Upper.Tile4x5.AllRuns
import SquareSite.Upper.Tile4x5.Chunk12
import SquareSite.Upper.Tile4x5.Chunk13
import SquareSite.Upper.Tile4x5.Chunk14
import SquareSite.Upper.Tile4x5.Chunk15

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace SquareSite.Upper.Tile4x5
open SquareSite SquareSite.Upper.TorusRusso SquareSite.Upper.TileVerifier SquareSite.Upper.TilePartition SquareSite.Upper.TileMaster SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Witness

private theorem hleaf_519 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 519)) =
        ((leafRunsFast 519).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 519 = leafB_519 := rfl
  have hruns : leafRunsFast 519 = leafRuns_519 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_519 2048 _ _ _ _ _ leafRuns_519 leafB_ok_519 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_520 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 520)) =
        ((leafRunsFast 520).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 520 = leafB_520 := rfl
  have hruns : leafRunsFast 520 = leafRuns_520 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_520 2048 _ _ _ _ _ leafRuns_520 leafB_ok_520 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_521 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 521)) =
        ((leafRunsFast 521).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 521 = leafB_521 := rfl
  have hruns : leafRunsFast 521 = leafRuns_521 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_521 2048 _ _ _ _ _ leafRuns_521 leafB_ok_521 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_522 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 522)) =
        ((leafRunsFast 522).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 522 = leafB_522 := rfl
  have hruns : leafRunsFast 522 = leafRuns_522 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_522 2048 _ _ _ _ _ leafRuns_522 leafB_ok_522 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_523 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 523)) =
        ((leafRunsFast 523).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 523 = leafB_523 := rfl
  have hruns : leafRunsFast 523 = leafRuns_523 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_523 2048 _ _ _ _ _ leafRuns_523 leafB_ok_523 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_524 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 524)) =
        ((leafRunsFast 524).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 524 = leafB_524 := rfl
  have hruns : leafRunsFast 524 = leafRuns_524 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_524 2048 _ _ _ _ _ leafRuns_524 leafB_ok_524 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_525 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 525)) =
        ((leafRunsFast 525).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 525 = leafB_525 := rfl
  have hruns : leafRunsFast 525 = leafRuns_525 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_525 2048 _ _ _ _ _ leafRuns_525 leafB_ok_525 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_526 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 526)) =
        ((leafRunsFast 526).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 526 = leafB_526 := rfl
  have hruns : leafRunsFast 526 = leafRuns_526 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_526 2048 _ _ _ _ _ leafRuns_526 leafB_ok_526 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_527 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 527)) =
        ((leafRunsFast 527).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 527 = leafB_527 := rfl
  have hruns : leafRunsFast 527 = leafRuns_527 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_527 2048 _ _ _ _ _ leafRuns_527 leafB_ok_527 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_528 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 528)) =
        ((leafRunsFast 528).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 528 = leafB_528 := rfl
  have hruns : leafRunsFast 528 = leafRuns_528 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_528 2048 _ _ _ _ _ leafRuns_528 leafB_ok_528 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_529 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 529)) =
        ((leafRunsFast 529).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 529 = leafB_529 := rfl
  have hruns : leafRunsFast 529 = leafRuns_529 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_529 2048 _ _ _ _ _ leafRuns_529 leafB_ok_529 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_530 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 530)) =
        ((leafRunsFast 530).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 530 = leafB_530 := rfl
  have hruns : leafRunsFast 530 = leafRuns_530 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_530 2048 _ _ _ _ _ leafRuns_530 leafB_ok_530 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_531 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 531)) =
        ((leafRunsFast 531).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 531 = leafB_531 := rfl
  have hruns : leafRunsFast 531 = leafRuns_531 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_531 2048 _ _ _ _ _ leafRuns_531 leafB_ok_531 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_532 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 532)) =
        ((leafRunsFast 532).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 532 = leafB_532 := rfl
  have hruns : leafRunsFast 532 = leafRuns_532 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_532 2048 _ _ _ _ _ leafRuns_532 leafB_ok_532 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_533 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 533)) =
        ((leafRunsFast 533).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 533 = leafB_533 := rfl
  have hruns : leafRunsFast 533 = leafRuns_533 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_533 2048 _ _ _ _ _ leafRuns_533 leafB_ok_533 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_534 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 534)) =
        ((leafRunsFast 534).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 534 = leafB_534 := rfl
  have hruns : leafRunsFast 534 = leafRuns_534 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_534 2048 _ _ _ _ _ leafRuns_534 leafB_ok_534 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_535 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 535)) =
        ((leafRunsFast 535).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 535 = leafB_535 := rfl
  have hruns : leafRunsFast 535 = leafRuns_535 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_535 2048 _ _ _ _ _ leafRuns_535 leafB_ok_535 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_536 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 536)) =
        ((leafRunsFast 536).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 536 = leafB_536 := rfl
  have hruns : leafRunsFast 536 = leafRuns_536 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_536 2048 _ _ _ _ _ leafRuns_536 leafB_ok_536 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_537 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 537)) =
        ((leafRunsFast 537).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 537 = leafB_537 := rfl
  have hruns : leafRunsFast 537 = leafRuns_537 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_537 2048 _ _ _ _ _ leafRuns_537 leafB_ok_537 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_538 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 538)) =
        ((leafRunsFast 538).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 538 = leafB_538 := rfl
  have hruns : leafRunsFast 538 = leafRuns_538 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_538 2048 _ _ _ _ _ leafRuns_538 leafB_ok_538 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_539 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 539)) =
        ((leafRunsFast 539).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 539 = leafB_539 := rfl
  have hruns : leafRunsFast 539 = leafRuns_539 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_539 2048 _ _ _ _ _ leafRuns_539 leafB_ok_539 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_540 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 540)) =
        ((leafRunsFast 540).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 540 = leafB_540 := rfl
  have hruns : leafRunsFast 540 = leafRuns_540 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_540 2048 _ _ _ _ _ leafRuns_540 leafB_ok_540 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_541 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 541)) =
        ((leafRunsFast 541).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 541 = leafB_541 := rfl
  have hruns : leafRunsFast 541 = leafRuns_541 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_541 2048 _ _ _ _ _ leafRuns_541 leafB_ok_541 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_542 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 542)) =
        ((leafRunsFast 542).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 542 = leafB_542 := rfl
  have hruns : leafRunsFast 542 = leafRuns_542 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_542 2048 _ _ _ _ _ leafRuns_542 leafB_ok_542 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_543 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 543)) =
        ((leafRunsFast 543).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 543 = leafB_543 := rfl
  have hruns : leafRunsFast 543 = leafRuns_543 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_543 2048 _ _ _ _ _ leafRuns_543 leafB_ok_543 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_544 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 544)) =
        ((leafRunsFast 544).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 544 = leafB_544 := rfl
  have hruns : leafRunsFast 544 = leafRuns_544 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_544 2048 _ _ _ _ _ leafRuns_544 leafB_ok_544 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_545 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 545)) =
        ((leafRunsFast 545).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 545 = leafB_545 := rfl
  have hruns : leafRunsFast 545 = leafRuns_545 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_545 2048 _ _ _ _ _ leafRuns_545 leafB_ok_545 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_546 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 546)) =
        ((leafRunsFast 546).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 546 = leafB_546 := rfl
  have hruns : leafRunsFast 546 = leafRuns_546 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_546 2048 _ _ _ _ _ leafRuns_546 leafB_ok_546 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_547 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 547)) =
        ((leafRunsFast 547).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 547 = leafB_547 := rfl
  have hruns : leafRunsFast 547 = leafRuns_547 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_547 2048 _ _ _ _ _ leafRuns_547 leafB_ok_547 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_548 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 548)) =
        ((leafRunsFast 548).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 548 = leafB_548 := rfl
  have hruns : leafRunsFast 548 = leafRuns_548 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_548 2048 _ _ _ _ _ leafRuns_548 leafB_ok_548 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_549 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 549)) =
        ((leafRunsFast 549).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 549 = leafB_549 := rfl
  have hruns : leafRunsFast 549 = leafRuns_549 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_549 2048 _ _ _ _ _ leafRuns_549 leafB_ok_549 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_550 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 550)) =
        ((leafRunsFast 550).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 550 = leafB_550 := rfl
  have hruns : leafRunsFast 550 = leafRuns_550 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_550 2048 _ _ _ _ _ leafRuns_550 leafB_ok_550 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_551 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 551)) =
        ((leafRunsFast 551).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 551 = leafB_551 := rfl
  have hruns : leafRunsFast 551 = leafRuns_551 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_551 2048 _ _ _ _ _ leafRuns_551 leafB_ok_551 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_552 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 552)) =
        ((leafRunsFast 552).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 552 = leafB_552 := rfl
  have hruns : leafRunsFast 552 = leafRuns_552 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_552 2048 _ _ _ _ _ leafRuns_552 leafB_ok_552 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_553 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 553)) =
        ((leafRunsFast 553).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 553 = leafB_553 := rfl
  have hruns : leafRunsFast 553 = leafRuns_553 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_553 2048 _ _ _ _ _ leafRuns_553 leafB_ok_553 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_554 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 554)) =
        ((leafRunsFast 554).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 554 = leafB_554 := rfl
  have hruns : leafRunsFast 554 = leafRuns_554 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_554 2048 _ _ _ _ _ leafRuns_554 leafB_ok_554 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_555 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 555)) =
        ((leafRunsFast 555).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 555 = leafB_555 := rfl
  have hruns : leafRunsFast 555 = leafRuns_555 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_555 2048 _ _ _ _ _ leafRuns_555 leafB_ok_555 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_556 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 556)) =
        ((leafRunsFast 556).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 556 = leafB_556 := rfl
  have hruns : leafRunsFast 556 = leafRuns_556 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_556 2048 _ _ _ _ _ leafRuns_556 leafB_ok_556 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_557 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 557)) =
        ((leafRunsFast 557).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 557 = leafB_557 := rfl
  have hruns : leafRunsFast 557 = leafRuns_557 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_557 2048 _ _ _ _ _ leafRuns_557 leafB_ok_557 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_558 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 558)) =
        ((leafRunsFast 558).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 558 = leafB_558 := rfl
  have hruns : leafRunsFast 558 = leafRuns_558 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_558 2048 _ _ _ _ _ leafRuns_558 leafB_ok_558 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_559 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 559)) =
        ((leafRunsFast 559).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 559 = leafB_559 := rfl
  have hruns : leafRunsFast 559 = leafRuns_559 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_559 2048 _ _ _ _ _ leafRuns_559 leafB_ok_559 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_560 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 560)) =
        ((leafRunsFast 560).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 560 = leafB_560 := rfl
  have hruns : leafRunsFast 560 = leafRuns_560 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_560 2048 _ _ _ _ _ leafRuns_560 leafB_ok_560 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_561 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 561)) =
        ((leafRunsFast 561).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 561 = leafB_561 := rfl
  have hruns : leafRunsFast 561 = leafRuns_561 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_561 2048 _ _ _ _ _ leafRuns_561 leafB_ok_561 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_562 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 562)) =
        ((leafRunsFast 562).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 562 = leafB_562 := rfl
  have hruns : leafRunsFast 562 = leafRuns_562 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_562 2048 _ _ _ _ _ leafRuns_562 leafB_ok_562 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_563 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 563)) =
        ((leafRunsFast 563).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 563 = leafB_563 := rfl
  have hruns : leafRunsFast 563 = leafRuns_563 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_563 2048 _ _ _ _ _ leafRuns_563 leafB_ok_563 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_564 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 564)) =
        ((leafRunsFast 564).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 564 = leafB_564 := rfl
  have hruns : leafRunsFast 564 = leafRuns_564 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_564 2048 _ _ _ _ _ leafRuns_564 leafB_ok_564 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_565 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 565)) =
        ((leafRunsFast 565).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 565 = leafB_565 := rfl
  have hruns : leafRunsFast 565 = leafRuns_565 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_565 2048 _ _ _ _ _ leafRuns_565 leafB_ok_565 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_566 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 566)) =
        ((leafRunsFast 566).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 566 = leafB_566 := rfl
  have hruns : leafRunsFast 566 = leafRuns_566 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_566 2048 _ _ _ _ _ leafRuns_566 leafB_ok_566 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_567 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 567)) =
        ((leafRunsFast 567).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 567 = leafB_567 := rfl
  have hruns : leafRunsFast 567 = leafRuns_567 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_567 2048 _ _ _ _ _ leafRuns_567 leafB_ok_567 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_568 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 568)) =
        ((leafRunsFast 568).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 568 = leafB_568 := rfl
  have hruns : leafRunsFast 568 = leafRuns_568 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_568 2048 _ _ _ _ _ leafRuns_568 leafB_ok_568 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_569 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 569)) =
        ((leafRunsFast 569).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 569 = leafB_569 := rfl
  have hruns : leafRunsFast 569 = leafRuns_569 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_569 2048 _ _ _ _ _ leafRuns_569 leafB_ok_569 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_570 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 570)) =
        ((leafRunsFast 570).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 570 = leafB_570 := rfl
  have hruns : leafRunsFast 570 = leafRuns_570 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_570 2048 _ _ _ _ _ leafRuns_570 leafB_ok_570 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_571 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 571)) =
        ((leafRunsFast 571).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 571 = leafB_571 := rfl
  have hruns : leafRunsFast 571 = leafRuns_571 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_571 2048 _ _ _ _ _ leafRuns_571 leafB_ok_571 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_572 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 572)) =
        ((leafRunsFast 572).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 572 = leafB_572 := rfl
  have hruns : leafRunsFast 572 = leafRuns_572 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_572 2048 _ _ _ _ _ leafRuns_572 leafB_ok_572 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_573 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 573)) =
        ((leafRunsFast 573).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 573 = leafB_573 := rfl
  have hruns : leafRunsFast 573 = leafRuns_573 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_573 2048 _ _ _ _ _ leafRuns_573 leafB_ok_573 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_574 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 574)) =
        ((leafRunsFast 574).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 574 = leafB_574 := rfl
  have hruns : leafRunsFast 574 = leafRuns_574 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_574 2048 _ _ _ _ _ leafRuns_574 leafB_ok_574 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_575 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 575)) =
        ((leafRunsFast 575).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 575 = leafB_575 := rfl
  have hruns : leafRunsFast 575 = leafRuns_575 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_575 2048 _ _ _ _ _ leafRuns_575 leafB_ok_575 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_576 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 576)) =
        ((leafRunsFast 576).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 576 = leafB_576 := rfl
  have hruns : leafRunsFast 576 = leafRuns_576 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_576 2048 _ _ _ _ _ leafRuns_576 leafB_ok_576 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_577 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 577)) =
        ((leafRunsFast 577).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 577 = leafB_577 := rfl
  have hruns : leafRunsFast 577 = leafRuns_577 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_577 2048 _ _ _ _ _ leafRuns_577 leafB_ok_577 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_578 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 578)) =
        ((leafRunsFast 578).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 578 = leafB_578 := rfl
  have hruns : leafRunsFast 578 = leafRuns_578 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_578 2048 _ _ _ _ _ leafRuns_578 leafB_ok_578 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_579 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 579)) =
        ((leafRunsFast 579).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 579 = leafB_579 := rfl
  have hruns : leafRunsFast 579 = leafRuns_579 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_579 2048 _ _ _ _ _ leafRuns_579 leafB_ok_579 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_580 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 580)) =
        ((leafRunsFast 580).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 580 = leafB_580 := rfl
  have hruns : leafRunsFast 580 = leafRuns_580 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_580 2048 _ _ _ _ _ leafRuns_580 leafB_ok_580 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_581 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 581)) =
        ((leafRunsFast 581).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 581 = leafB_581 := rfl
  have hruns : leafRunsFast 581 = leafRuns_581 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_581 2048 _ _ _ _ _ leafRuns_581 leafB_ok_581 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_582 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 582)) =
        ((leafRunsFast 582).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 582 = leafB_582 := rfl
  have hruns : leafRunsFast 582 = leafRuns_582 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_582 2048 _ _ _ _ _ leafRuns_582 leafB_ok_582 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_583 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 583)) =
        ((leafRunsFast 583).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 583 = leafB_583 := rfl
  have hruns : leafRunsFast 583 = leafRuns_583 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_583 2048 _ _ _ _ _ leafRuns_583 leafB_ok_583 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_584 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 584)) =
        ((leafRunsFast 584).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 584 = leafB_584 := rfl
  have hruns : leafRunsFast 584 = leafRuns_584 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_584 2048 _ _ _ _ _ leafRuns_584 leafB_ok_584 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_585 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 585)) =
        ((leafRunsFast 585).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 585 = leafB_585 := rfl
  have hruns : leafRunsFast 585 = leafRuns_585 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_585 2048 _ _ _ _ _ leafRuns_585 leafB_ok_585 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_586 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 586)) =
        ((leafRunsFast 586).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 586 = leafB_586 := rfl
  have hruns : leafRunsFast 586 = leafRuns_586 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_586 2048 _ _ _ _ _ leafRuns_586 leafB_ok_586 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_587 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 587)) =
        ((leafRunsFast 587).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 587 = leafB_587 := rfl
  have hruns : leafRunsFast 587 = leafRuns_587 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_587 2048 _ _ _ _ _ leafRuns_587 leafB_ok_587 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_588 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 588)) =
        ((leafRunsFast 588).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 588 = leafB_588 := rfl
  have hruns : leafRunsFast 588 = leafRuns_588 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_588 2048 _ _ _ _ _ leafRuns_588 leafB_ok_588 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_589 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 589)) =
        ((leafRunsFast 589).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 589 = leafB_589 := rfl
  have hruns : leafRunsFast 589 = leafRuns_589 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_589 2048 _ _ _ _ _ leafRuns_589 leafB_ok_589 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_590 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 590)) =
        ((leafRunsFast 590).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 590 = leafB_590 := rfl
  have hruns : leafRunsFast 590 = leafRuns_590 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_590 2048 _ _ _ _ _ leafRuns_590 leafB_ok_590 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_591 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 591)) =
        ((leafRunsFast 591).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 591 = leafB_591 := rfl
  have hruns : leafRunsFast 591 = leafRuns_591 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_591 2048 _ _ _ _ _ leafRuns_591 leafB_ok_591 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_592 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 592)) =
        ((leafRunsFast 592).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 592 = leafB_592 := rfl
  have hruns : leafRunsFast 592 = leafRuns_592 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_592 2048 _ _ _ _ _ leafRuns_592 leafB_ok_592 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_593 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 593)) =
        ((leafRunsFast 593).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 593 = leafB_593 := rfl
  have hruns : leafRunsFast 593 = leafRuns_593 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_593 2048 _ _ _ _ _ leafRuns_593 leafB_ok_593 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_594 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 594)) =
        ((leafRunsFast 594).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 594 = leafB_594 := rfl
  have hruns : leafRunsFast 594 = leafRuns_594 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_594 2048 _ _ _ _ _ leafRuns_594 leafB_ok_594 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_595 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 595)) =
        ((leafRunsFast 595).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 595 = leafB_595 := rfl
  have hruns : leafRunsFast 595 = leafRuns_595 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_595 2048 _ _ _ _ _ leafRuns_595 leafB_ok_595 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_596 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 596)) =
        ((leafRunsFast 596).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 596 = leafB_596 := rfl
  have hruns : leafRunsFast 596 = leafRuns_596 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_596 2048 _ _ _ _ _ leafRuns_596 leafB_ok_596 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_597 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 597)) =
        ((leafRunsFast 597).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 597 = leafB_597 := rfl
  have hruns : leafRunsFast 597 = leafRuns_597 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_597 2048 _ _ _ _ _ leafRuns_597 leafB_ok_597 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_598 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 598)) =
        ((leafRunsFast 598).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 598 = leafB_598 := rfl
  have hruns : leafRunsFast 598 = leafRuns_598 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_598 2048 _ _ _ _ _ leafRuns_598 leafB_ok_598 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_599 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 599)) =
        ((leafRunsFast 599).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 599 = leafB_599 := rfl
  have hruns : leafRunsFast 599 = leafRuns_599 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_599 2048 _ _ _ _ _ leafRuns_599 leafB_ok_599 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_600 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 600)) =
        ((leafRunsFast 600).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 600 = leafB_600 := rfl
  have hruns : leafRunsFast 600 = leafRuns_600 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_600 2048 _ _ _ _ _ leafRuns_600 leafB_ok_600 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_601 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 601)) =
        ((leafRunsFast 601).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 601 = leafB_601 := rfl
  have hruns : leafRunsFast 601 = leafRuns_601 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_601 2048 _ _ _ _ _ leafRuns_601 leafB_ok_601 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_602 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 602)) =
        ((leafRunsFast 602).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 602 = leafB_602 := rfl
  have hruns : leafRunsFast 602 = leafRuns_602 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_602 2048 _ _ _ _ _ leafRuns_602 leafB_ok_602 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_603 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 603)) =
        ((leafRunsFast 603).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 603 = leafB_603 := rfl
  have hruns : leafRunsFast 603 = leafRuns_603 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_603 2048 _ _ _ _ _ leafRuns_603 leafB_ok_603 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_604 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 604)) =
        ((leafRunsFast 604).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 604 = leafB_604 := rfl
  have hruns : leafRunsFast 604 = leafRuns_604 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_604 2048 _ _ _ _ _ leafRuns_604 leafB_ok_604 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_605 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 605)) =
        ((leafRunsFast 605).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 605 = leafB_605 := rfl
  have hruns : leafRunsFast 605 = leafRuns_605 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_605 2048 _ _ _ _ _ leafRuns_605 leafB_ok_605 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_606 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 606)) =
        ((leafRunsFast 606).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 606 = leafB_606 := rfl
  have hruns : leafRunsFast 606 = leafRuns_606 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_606 2048 _ _ _ _ _ leafRuns_606 leafB_ok_606 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_607 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 607)) =
        ((leafRunsFast 607).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 607 = leafB_607 := rfl
  have hruns : leafRunsFast 607 = leafRuns_607 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_607 2048 _ _ _ _ _ leafRuns_607 leafB_ok_607 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_608 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 608)) =
        ((leafRunsFast 608).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 608 = leafB_608 := rfl
  have hruns : leafRunsFast 608 = leafRuns_608 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_608 2048 _ _ _ _ _ leafRuns_608 leafB_ok_608 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_609 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 609)) =
        ((leafRunsFast 609).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 609 = leafB_609 := rfl
  have hruns : leafRunsFast 609 = leafRuns_609 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_609 2048 _ _ _ _ _ leafRuns_609 leafB_ok_609 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_610 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 610)) =
        ((leafRunsFast 610).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 610 = leafB_610 := rfl
  have hruns : leafRunsFast 610 = leafRuns_610 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_610 2048 _ _ _ _ _ leafRuns_610 leafB_ok_610 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_611 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 611)) =
        ((leafRunsFast 611).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 611 = leafB_611 := rfl
  have hruns : leafRunsFast 611 = leafRuns_611 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_611 2048 _ _ _ _ _ leafRuns_611 leafB_ok_611 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_612 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 612)) =
        ((leafRunsFast 612).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 612 = leafB_612 := rfl
  have hruns : leafRunsFast 612 = leafRuns_612 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_612 2048 _ _ _ _ _ leafRuns_612 leafB_ok_612 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_613 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 613)) =
        ((leafRunsFast 613).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 613 = leafB_613 := rfl
  have hruns : leafRunsFast 613 = leafRuns_613 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_613 2048 _ _ _ _ _ leafRuns_613 leafB_ok_613 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_614 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 614)) =
        ((leafRunsFast 614).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 614 = leafB_614 := rfl
  have hruns : leafRunsFast 614 = leafRuns_614 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_614 2048 _ _ _ _ _ leafRuns_614 leafB_ok_614 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_615 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 615)) =
        ((leafRunsFast 615).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 615 = leafB_615 := rfl
  have hruns : leafRunsFast 615 = leafRuns_615 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_615 2048 _ _ _ _ _ leafRuns_615 leafB_ok_615 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_616 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 616)) =
        ((leafRunsFast 616).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 616 = leafB_616 := rfl
  have hruns : leafRunsFast 616 = leafRuns_616 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_616 2048 _ _ _ _ _ leafRuns_616 leafB_ok_616 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_617 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 617)) =
        ((leafRunsFast 617).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 617 = leafB_617 := rfl
  have hruns : leafRunsFast 617 = leafRuns_617 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_617 2048 _ _ _ _ _ leafRuns_617 leafB_ok_617 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_618 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 618)) =
        ((leafRunsFast 618).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 618 = leafB_618 := rfl
  have hruns : leafRunsFast 618 = leafRuns_618 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_618 2048 _ _ _ _ _ leafRuns_618 leafB_ok_618 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_619 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 619)) =
        ((leafRunsFast 619).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 619 = leafB_619 := rfl
  have hruns : leafRunsFast 619 = leafRuns_619 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_619 2048 _ _ _ _ _ leafRuns_619 leafB_ok_619 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_620 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 620)) =
        ((leafRunsFast 620).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 620 = leafB_620 := rfl
  have hruns : leafRunsFast 620 = leafRuns_620 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_620 2048 _ _ _ _ _ leafRuns_620 leafB_ok_620 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_621 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 621)) =
        ((leafRunsFast 621).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 621 = leafB_621 := rfl
  have hruns : leafRunsFast 621 = leafRuns_621 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_621 2048 _ _ _ _ _ leafRuns_621 leafB_ok_621 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_622 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 622)) =
        ((leafRunsFast 622).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 622 = leafB_622 := rfl
  have hruns : leafRunsFast 622 = leafRuns_622 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_622 2048 _ _ _ _ _ leafRuns_622 leafB_ok_622 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_623 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 623)) =
        ((leafRunsFast 623).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 623 = leafB_623 := rfl
  have hruns : leafRunsFast 623 = leafRuns_623 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_623 2048 _ _ _ _ _ leafRuns_623 leafB_ok_623 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_624 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 624)) =
        ((leafRunsFast 624).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 624 = leafB_624 := rfl
  have hruns : leafRunsFast 624 = leafRuns_624 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_624 2048 _ _ _ _ _ leafRuns_624 leafB_ok_624 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_625 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 625)) =
        ((leafRunsFast 625).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 625 = leafB_625 := rfl
  have hruns : leafRunsFast 625 = leafRuns_625 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_625 2048 _ _ _ _ _ leafRuns_625 leafB_ok_625 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_626 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 626)) =
        ((leafRunsFast 626).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 626 = leafB_626 := rfl
  have hruns : leafRunsFast 626 = leafRuns_626 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_626 2048 _ _ _ _ _ leafRuns_626 leafB_ok_626 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_627 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 627)) =
        ((leafRunsFast 627).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 627 = leafB_627 := rfl
  have hruns : leafRunsFast 627 = leafRuns_627 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_627 2048 _ _ _ _ _ leafRuns_627 leafB_ok_627 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_628 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 628)) =
        ((leafRunsFast 628).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 628 = leafB_628 := rfl
  have hruns : leafRunsFast 628 = leafRuns_628 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_628 2048 _ _ _ _ _ leafRuns_628 leafB_ok_628 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_629 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 629)) =
        ((leafRunsFast 629).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 629 = leafB_629 := rfl
  have hruns : leafRunsFast 629 = leafRuns_629 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_629 2048 _ _ _ _ _ leafRuns_629 leafB_ok_629 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_630 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 630)) =
        ((leafRunsFast 630).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 630 = leafB_630 := rfl
  have hruns : leafRunsFast 630 = leafRuns_630 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_630 2048 _ _ _ _ _ leafRuns_630 leafB_ok_630 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_631 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 631)) =
        ((leafRunsFast 631).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 631 = leafB_631 := rfl
  have hruns : leafRunsFast 631 = leafRuns_631 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_631 2048 _ _ _ _ _ leafRuns_631 leafB_ok_631 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_632 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 632)) =
        ((leafRunsFast 632).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 632 = leafB_632 := rfl
  have hruns : leafRunsFast 632 = leafRuns_632 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_632 2048 _ _ _ _ _ leafRuns_632 leafB_ok_632 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_633 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 633)) =
        ((leafRunsFast 633).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 633 = leafB_633 := rfl
  have hruns : leafRunsFast 633 = leafRuns_633 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_633 2048 _ _ _ _ _ leafRuns_633 leafB_ok_633 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_634 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 634)) =
        ((leafRunsFast 634).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 634 = leafB_634 := rfl
  have hruns : leafRunsFast 634 = leafRuns_634 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_634 2048 _ _ _ _ _ leafRuns_634 leafB_ok_634 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_635 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 635)) =
        ((leafRunsFast 635).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 635 = leafB_635 := rfl
  have hruns : leafRunsFast 635 = leafRuns_635 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_635 2048 _ _ _ _ _ leafRuns_635 leafB_ok_635 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_636 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 636)) =
        ((leafRunsFast 636).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 636 = leafB_636 := rfl
  have hruns : leafRunsFast 636 = leafRuns_636 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_636 2048 _ _ _ _ _ leafRuns_636 leafB_ok_636 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_637 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 637)) =
        ((leafRunsFast 637).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 637 = leafB_637 := rfl
  have hruns : leafRunsFast 637 = leafRuns_637 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_637 2048 _ _ _ _ _ leafRuns_637 leafB_ok_637 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_638 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 638)) =
        ((leafRunsFast 638).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 638 = leafB_638 := rfl
  have hruns : leafRunsFast 638 = leafRuns_638 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_638 2048 _ _ _ _ _ leafRuns_638 leafB_ok_638 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_639 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 639)) =
        ((leafRunsFast 639).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 639 = leafB_639 := rfl
  have hruns : leafRunsFast 639 = leafRuns_639 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_639 2048 _ _ _ _ _ leafRuns_639 leafB_ok_639 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_640 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 640)) =
        ((leafRunsFast 640).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 640 = leafB_640 := rfl
  have hruns : leafRunsFast 640 = leafRuns_640 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_640 2048 _ _ _ _ _ leafRuns_640 leafB_ok_640 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_641 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 641)) =
        ((leafRunsFast 641).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 641 = leafB_641 := rfl
  have hruns : leafRunsFast 641 = leafRuns_641 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_641 2048 _ _ _ _ _ leafRuns_641 leafB_ok_641 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_642 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 642)) =
        ((leafRunsFast 642).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 642 = leafB_642 := rfl
  have hruns : leafRunsFast 642 = leafRuns_642 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_642 2048 _ _ _ _ _ leafRuns_642 leafB_ok_642 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_643 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 643)) =
        ((leafRunsFast 643).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 643 = leafB_643 := rfl
  have hruns : leafRunsFast 643 = leafRuns_643 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_643 2048 _ _ _ _ _ leafRuns_643 leafB_ok_643 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_644 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 644)) =
        ((leafRunsFast 644).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 644 = leafB_644 := rfl
  have hruns : leafRunsFast 644 = leafRuns_644 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_644 2048 _ _ _ _ _ leafRuns_644 leafB_ok_644 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_645 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 645)) =
        ((leafRunsFast 645).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 645 = leafB_645 := rfl
  have hruns : leafRunsFast 645 = leafRuns_645 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_645 2048 _ _ _ _ _ leafRuns_645 leafB_ok_645 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_646 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 646)) =
        ((leafRunsFast 646).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 646 = leafB_646 := rfl
  have hruns : leafRunsFast 646 = leafRuns_646 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_646 2048 _ _ _ _ _ leafRuns_646 leafB_ok_646 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_647 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 647)) =
        ((leafRunsFast 647).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 647 = leafB_647 := rfl
  have hruns : leafRunsFast 647 = leafRuns_647 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_647 2048 _ _ _ _ _ leafRuns_647 leafB_ok_647 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_648 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 648)) =
        ((leafRunsFast 648).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 648 = leafB_648 := rfl
  have hruns : leafRunsFast 648 = leafRuns_648 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_648 2048 _ _ _ _ _ leafRuns_648 leafB_ok_648 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_649 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 649)) =
        ((leafRunsFast 649).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 649 = leafB_649 := rfl
  have hruns : leafRunsFast 649 = leafRuns_649 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_649 2048 _ _ _ _ _ leafRuns_649 leafB_ok_649 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_650 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 650)) =
        ((leafRunsFast 650).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 650 = leafB_650 := rfl
  have hruns : leafRunsFast 650 = leafRuns_650 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_650 2048 _ _ _ _ _ leafRuns_650 leafB_ok_650 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_651 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 651)) =
        ((leafRunsFast 651).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 651 = leafB_651 := rfl
  have hruns : leafRunsFast 651 = leafRuns_651 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_651 2048 _ _ _ _ _ leafRuns_651 leafB_ok_651 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_652 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 652)) =
        ((leafRunsFast 652).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 652 = leafB_652 := rfl
  have hruns : leafRunsFast 652 = leafRuns_652 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_652 2048 _ _ _ _ _ leafRuns_652 leafB_ok_652 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_653 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 653)) =
        ((leafRunsFast 653).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 653 = leafB_653 := rfl
  have hruns : leafRunsFast 653 = leafRuns_653 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_653 2048 _ _ _ _ _ leafRuns_653 leafB_ok_653 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_654 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 654)) =
        ((leafRunsFast 654).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 654 = leafB_654 := rfl
  have hruns : leafRunsFast 654 = leafRuns_654 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_654 2048 _ _ _ _ _ leafRuns_654 leafB_ok_654 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_655 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 655)) =
        ((leafRunsFast 655).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 655 = leafB_655 := rfl
  have hruns : leafRunsFast 655 = leafRuns_655 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_655 2048 _ _ _ _ _ leafRuns_655 leafB_ok_655 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_656 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 656)) =
        ((leafRunsFast 656).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 656 = leafB_656 := rfl
  have hruns : leafRunsFast 656 = leafRuns_656 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_656 2048 _ _ _ _ _ leafRuns_656 leafB_ok_656 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_657 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 657)) =
        ((leafRunsFast 657).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 657 = leafB_657 := rfl
  have hruns : leafRunsFast 657 = leafRuns_657 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_657 2048 _ _ _ _ _ leafRuns_657 leafB_ok_657 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_658 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 658)) =
        ((leafRunsFast 658).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 658 = leafB_658 := rfl
  have hruns : leafRunsFast 658 = leafRuns_658 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_658 2048 _ _ _ _ _ leafRuns_658 leafB_ok_658 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_659 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 659)) =
        ((leafRunsFast 659).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 659 = leafB_659 := rfl
  have hruns : leafRunsFast 659 = leafRuns_659 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_659 2048 _ _ _ _ _ leafRuns_659 leafB_ok_659 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_660 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 660)) =
        ((leafRunsFast 660).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 660 = leafB_660 := rfl
  have hruns : leafRunsFast 660 = leafRuns_660 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_660 2048 _ _ _ _ _ leafRuns_660 leafB_ok_660 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_661 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 661)) =
        ((leafRunsFast 661).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 661 = leafB_661 := rfl
  have hruns : leafRunsFast 661 = leafRuns_661 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_661 2048 _ _ _ _ _ leafRuns_661 leafB_ok_661 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_662 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 662)) =
        ((leafRunsFast 662).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 662 = leafB_662 := rfl
  have hruns : leafRunsFast 662 = leafRuns_662 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_662 2048 _ _ _ _ _ leafRuns_662 leafB_ok_662 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_663 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 663)) =
        ((leafRunsFast 663).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 663 = leafB_663 := rfl
  have hruns : leafRunsFast 663 = leafRuns_663 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_663 2048 _ _ _ _ _ leafRuns_663 leafB_ok_663 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_664 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 664)) =
        ((leafRunsFast 664).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 664 = leafB_664 := rfl
  have hruns : leafRunsFast 664 = leafRuns_664 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_664 2048 _ _ _ _ _ leafRuns_664 leafB_ok_664 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_665 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 665)) =
        ((leafRunsFast 665).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 665 = leafB_665 := rfl
  have hruns : leafRunsFast 665 = leafRuns_665 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_665 2048 _ _ _ _ _ leafRuns_665 leafB_ok_665 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_666 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 666)) =
        ((leafRunsFast 666).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 666 = leafB_666 := rfl
  have hruns : leafRunsFast 666 = leafRuns_666 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_666 2048 _ _ _ _ _ leafRuns_666 leafB_ok_666 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_667 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 667)) =
        ((leafRunsFast 667).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 667 = leafB_667 := rfl
  have hruns : leafRunsFast 667 = leafRuns_667 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_667 2048 _ _ _ _ _ leafRuns_667 leafB_ok_667 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_668 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 668)) =
        ((leafRunsFast 668).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 668 = leafB_668 := rfl
  have hruns : leafRunsFast 668 = leafRuns_668 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_668 2048 _ _ _ _ _ leafRuns_668 leafB_ok_668 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_669 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 669)) =
        ((leafRunsFast 669).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 669 = leafB_669 := rfl
  have hruns : leafRunsFast 669 = leafRuns_669 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_669 2048 _ _ _ _ _ leafRuns_669 leafB_ok_669 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_670 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 670)) =
        ((leafRunsFast 670).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 670 = leafB_670 := rfl
  have hruns : leafRunsFast 670 = leafRuns_670 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_670 2048 _ _ _ _ _ leafRuns_670 leafB_ok_670 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_671 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 671)) =
        ((leafRunsFast 671).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 671 = leafB_671 := rfl
  have hruns : leafRunsFast 671 = leafRuns_671 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_671 2048 _ _ _ _ _ leafRuns_671 leafB_ok_671 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_672 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 672)) =
        ((leafRunsFast 672).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 672 = leafB_672 := rfl
  have hruns : leafRunsFast 672 = leafRuns_672 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_672 2048 _ _ _ _ _ leafRuns_672 leafB_ok_672 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_673 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 673)) =
        ((leafRunsFast 673).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 673 = leafB_673 := rfl
  have hruns : leafRunsFast 673 = leafRuns_673 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_673 2048 _ _ _ _ _ leafRuns_673 leafB_ok_673 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_674 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 674)) =
        ((leafRunsFast 674).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 674 = leafB_674 := rfl
  have hruns : leafRunsFast 674 = leafRuns_674 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_674 2048 _ _ _ _ _ leafRuns_674 leafB_ok_674 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_675 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 675)) =
        ((leafRunsFast 675).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 675 = leafB_675 := rfl
  have hruns : leafRunsFast 675 = leafRuns_675 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_675 2048 _ _ _ _ _ leafRuns_675 leafB_ok_675 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_676 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 676)) =
        ((leafRunsFast 676).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 676 = leafB_676 := rfl
  have hruns : leafRunsFast 676 = leafRuns_676 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_676 2048 _ _ _ _ _ leafRuns_676 leafB_ok_676 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_677 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 677)) =
        ((leafRunsFast 677).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 677 = leafB_677 := rfl
  have hruns : leafRunsFast 677 = leafRuns_677 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_677 2048 _ _ _ _ _ leafRuns_677 leafB_ok_677 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_678 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 678)) =
        ((leafRunsFast 678).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 678 = leafB_678 := rfl
  have hruns : leafRunsFast 678 = leafRuns_678 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_678 2048 _ _ _ _ _ leafRuns_678 leafB_ok_678 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_679 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 679)) =
        ((leafRunsFast 679).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 679 = leafB_679 := rfl
  have hruns : leafRunsFast 679 = leafRuns_679 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_679 2048 _ _ _ _ _ leafRuns_679 leafB_ok_679 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_680 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 680)) =
        ((leafRunsFast 680).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 680 = leafB_680 := rfl
  have hruns : leafRunsFast 680 = leafRuns_680 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_680 2048 _ _ _ _ _ leafRuns_680 leafB_ok_680 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_681 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 681)) =
        ((leafRunsFast 681).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 681 = leafB_681 := rfl
  have hruns : leafRunsFast 681 = leafRuns_681 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_681 2048 _ _ _ _ _ leafRuns_681 leafB_ok_681 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_682 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 682)) =
        ((leafRunsFast 682).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 682 = leafB_682 := rfl
  have hruns : leafRunsFast 682 = leafRuns_682 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_682 2048 _ _ _ _ _ leafRuns_682 leafB_ok_682 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_683 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 683)) =
        ((leafRunsFast 683).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 683 = leafB_683 := rfl
  have hruns : leafRunsFast 683 = leafRuns_683 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_683 2048 _ _ _ _ _ leafRuns_683 leafB_ok_683 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_684 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 684)) =
        ((leafRunsFast 684).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 684 = leafB_684 := rfl
  have hruns : leafRunsFast 684 = leafRuns_684 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_684 2048 _ _ _ _ _ leafRuns_684 leafB_ok_684 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_685 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 685)) =
        ((leafRunsFast 685).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 685 = leafB_685 := rfl
  have hruns : leafRunsFast 685 = leafRuns_685 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_685 2048 _ _ _ _ _ leafRuns_685 leafB_ok_685 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_686 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 686)) =
        ((leafRunsFast 686).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 686 = leafB_686 := rfl
  have hruns : leafRunsFast 686 = leafRuns_686 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_686 2048 _ _ _ _ _ leafRuns_686 leafB_ok_686 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_687 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 687)) =
        ((leafRunsFast 687).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 687 = leafB_687 := rfl
  have hruns : leafRunsFast 687 = leafRuns_687 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_687 2048 _ _ _ _ _ leafRuns_687 leafB_ok_687 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_688 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 688)) =
        ((leafRunsFast 688).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 688 = leafB_688 := rfl
  have hruns : leafRunsFast 688 = leafRuns_688 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_688 2048 _ _ _ _ _ leafRuns_688 leafB_ok_688 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_689 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 689)) =
        ((leafRunsFast 689).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 689 = leafB_689 := rfl
  have hruns : leafRunsFast 689 = leafRuns_689 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_689 2048 _ _ _ _ _ leafRuns_689 leafB_ok_689 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_690 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 690)) =
        ((leafRunsFast 690).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 690 = leafB_690 := rfl
  have hruns : leafRunsFast 690 = leafRuns_690 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_690 2048 _ _ _ _ _ leafRuns_690 leafB_ok_690 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_691 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 691)) =
        ((leafRunsFast 691).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 691 = leafB_691 := rfl
  have hruns : leafRunsFast 691 = leafRuns_691 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_691 2048 _ _ _ _ _ leafRuns_691 leafB_ok_691 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_692 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 692)) =
        ((leafRunsFast 692).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 692 = leafB_692 := rfl
  have hruns : leafRunsFast 692 = leafRuns_692 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_692 769 _ _ _ _ _ leafRuns_692 leafB_ok_692 g hmono hX hY Φm Φc Φa Φd

theorem geomGroup3_active (idx : ℕ) (hlo : 519 ≤ idx) (hhi : idx < 693) :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB idx)) =
        ((leafRunsFast idx).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  if hlt : idx < 606 then
    if hlt : idx < 562 then
      if hlt : idx < 540 then
        if hlt : idx < 529 then
          if hlt : idx < 524 then
            if hlt : idx < 521 then
              if hlt : idx < 520 then
                have h : idx = 519 := by omega
                subst h; exact hleaf_519
              else
                have h : idx = 520 := by omega
                subst h; exact hleaf_520
            else
              if hlt : idx < 522 then
                have h : idx = 521 := by omega
                subst h; exact hleaf_521
              else
                if hlt : idx < 523 then
                  have h : idx = 522 := by omega
                  subst h; exact hleaf_522
                else
                  have h : idx = 523 := by omega
                  subst h; exact hleaf_523
          else
            if hlt : idx < 526 then
              if hlt : idx < 525 then
                have h : idx = 524 := by omega
                subst h; exact hleaf_524
              else
                have h : idx = 525 := by omega
                subst h; exact hleaf_525
            else
              if hlt : idx < 527 then
                have h : idx = 526 := by omega
                subst h; exact hleaf_526
              else
                if hlt : idx < 528 then
                  have h : idx = 527 := by omega
                  subst h; exact hleaf_527
                else
                  have h : idx = 528 := by omega
                  subst h; exact hleaf_528
        else
          if hlt : idx < 534 then
            if hlt : idx < 531 then
              if hlt : idx < 530 then
                have h : idx = 529 := by omega
                subst h; exact hleaf_529
              else
                have h : idx = 530 := by omega
                subst h; exact hleaf_530
            else
              if hlt : idx < 532 then
                have h : idx = 531 := by omega
                subst h; exact hleaf_531
              else
                if hlt : idx < 533 then
                  have h : idx = 532 := by omega
                  subst h; exact hleaf_532
                else
                  have h : idx = 533 := by omega
                  subst h; exact hleaf_533
          else
            if hlt : idx < 537 then
              if hlt : idx < 535 then
                have h : idx = 534 := by omega
                subst h; exact hleaf_534
              else
                if hlt : idx < 536 then
                  have h : idx = 535 := by omega
                  subst h; exact hleaf_535
                else
                  have h : idx = 536 := by omega
                  subst h; exact hleaf_536
            else
              if hlt : idx < 538 then
                have h : idx = 537 := by omega
                subst h; exact hleaf_537
              else
                if hlt : idx < 539 then
                  have h : idx = 538 := by omega
                  subst h; exact hleaf_538
                else
                  have h : idx = 539 := by omega
                  subst h; exact hleaf_539
      else
        if hlt : idx < 551 then
          if hlt : idx < 545 then
            if hlt : idx < 542 then
              if hlt : idx < 541 then
                have h : idx = 540 := by omega
                subst h; exact hleaf_540
              else
                have h : idx = 541 := by omega
                subst h; exact hleaf_541
            else
              if hlt : idx < 543 then
                have h : idx = 542 := by omega
                subst h; exact hleaf_542
              else
                if hlt : idx < 544 then
                  have h : idx = 543 := by omega
                  subst h; exact hleaf_543
                else
                  have h : idx = 544 := by omega
                  subst h; exact hleaf_544
          else
            if hlt : idx < 548 then
              if hlt : idx < 546 then
                have h : idx = 545 := by omega
                subst h; exact hleaf_545
              else
                if hlt : idx < 547 then
                  have h : idx = 546 := by omega
                  subst h; exact hleaf_546
                else
                  have h : idx = 547 := by omega
                  subst h; exact hleaf_547
            else
              if hlt : idx < 549 then
                have h : idx = 548 := by omega
                subst h; exact hleaf_548
              else
                if hlt : idx < 550 then
                  have h : idx = 549 := by omega
                  subst h; exact hleaf_549
                else
                  have h : idx = 550 := by omega
                  subst h; exact hleaf_550
        else
          if hlt : idx < 556 then
            if hlt : idx < 553 then
              if hlt : idx < 552 then
                have h : idx = 551 := by omega
                subst h; exact hleaf_551
              else
                have h : idx = 552 := by omega
                subst h; exact hleaf_552
            else
              if hlt : idx < 554 then
                have h : idx = 553 := by omega
                subst h; exact hleaf_553
              else
                if hlt : idx < 555 then
                  have h : idx = 554 := by omega
                  subst h; exact hleaf_554
                else
                  have h : idx = 555 := by omega
                  subst h; exact hleaf_555
          else
            if hlt : idx < 559 then
              if hlt : idx < 557 then
                have h : idx = 556 := by omega
                subst h; exact hleaf_556
              else
                if hlt : idx < 558 then
                  have h : idx = 557 := by omega
                  subst h; exact hleaf_557
                else
                  have h : idx = 558 := by omega
                  subst h; exact hleaf_558
            else
              if hlt : idx < 560 then
                have h : idx = 559 := by omega
                subst h; exact hleaf_559
              else
                if hlt : idx < 561 then
                  have h : idx = 560 := by omega
                  subst h; exact hleaf_560
                else
                  have h : idx = 561 := by omega
                  subst h; exact hleaf_561
    else
      if hlt : idx < 584 then
        if hlt : idx < 573 then
          if hlt : idx < 567 then
            if hlt : idx < 564 then
              if hlt : idx < 563 then
                have h : idx = 562 := by omega
                subst h; exact hleaf_562
              else
                have h : idx = 563 := by omega
                subst h; exact hleaf_563
            else
              if hlt : idx < 565 then
                have h : idx = 564 := by omega
                subst h; exact hleaf_564
              else
                if hlt : idx < 566 then
                  have h : idx = 565 := by omega
                  subst h; exact hleaf_565
                else
                  have h : idx = 566 := by omega
                  subst h; exact hleaf_566
          else
            if hlt : idx < 570 then
              if hlt : idx < 568 then
                have h : idx = 567 := by omega
                subst h; exact hleaf_567
              else
                if hlt : idx < 569 then
                  have h : idx = 568 := by omega
                  subst h; exact hleaf_568
                else
                  have h : idx = 569 := by omega
                  subst h; exact hleaf_569
            else
              if hlt : idx < 571 then
                have h : idx = 570 := by omega
                subst h; exact hleaf_570
              else
                if hlt : idx < 572 then
                  have h : idx = 571 := by omega
                  subst h; exact hleaf_571
                else
                  have h : idx = 572 := by omega
                  subst h; exact hleaf_572
        else
          if hlt : idx < 578 then
            if hlt : idx < 575 then
              if hlt : idx < 574 then
                have h : idx = 573 := by omega
                subst h; exact hleaf_573
              else
                have h : idx = 574 := by omega
                subst h; exact hleaf_574
            else
              if hlt : idx < 576 then
                have h : idx = 575 := by omega
                subst h; exact hleaf_575
              else
                if hlt : idx < 577 then
                  have h : idx = 576 := by omega
                  subst h; exact hleaf_576
                else
                  have h : idx = 577 := by omega
                  subst h; exact hleaf_577
          else
            if hlt : idx < 581 then
              if hlt : idx < 579 then
                have h : idx = 578 := by omega
                subst h; exact hleaf_578
              else
                if hlt : idx < 580 then
                  have h : idx = 579 := by omega
                  subst h; exact hleaf_579
                else
                  have h : idx = 580 := by omega
                  subst h; exact hleaf_580
            else
              if hlt : idx < 582 then
                have h : idx = 581 := by omega
                subst h; exact hleaf_581
              else
                if hlt : idx < 583 then
                  have h : idx = 582 := by omega
                  subst h; exact hleaf_582
                else
                  have h : idx = 583 := by omega
                  subst h; exact hleaf_583
      else
        if hlt : idx < 595 then
          if hlt : idx < 589 then
            if hlt : idx < 586 then
              if hlt : idx < 585 then
                have h : idx = 584 := by omega
                subst h; exact hleaf_584
              else
                have h : idx = 585 := by omega
                subst h; exact hleaf_585
            else
              if hlt : idx < 587 then
                have h : idx = 586 := by omega
                subst h; exact hleaf_586
              else
                if hlt : idx < 588 then
                  have h : idx = 587 := by omega
                  subst h; exact hleaf_587
                else
                  have h : idx = 588 := by omega
                  subst h; exact hleaf_588
          else
            if hlt : idx < 592 then
              if hlt : idx < 590 then
                have h : idx = 589 := by omega
                subst h; exact hleaf_589
              else
                if hlt : idx < 591 then
                  have h : idx = 590 := by omega
                  subst h; exact hleaf_590
                else
                  have h : idx = 591 := by omega
                  subst h; exact hleaf_591
            else
              if hlt : idx < 593 then
                have h : idx = 592 := by omega
                subst h; exact hleaf_592
              else
                if hlt : idx < 594 then
                  have h : idx = 593 := by omega
                  subst h; exact hleaf_593
                else
                  have h : idx = 594 := by omega
                  subst h; exact hleaf_594
        else
          if hlt : idx < 600 then
            if hlt : idx < 597 then
              if hlt : idx < 596 then
                have h : idx = 595 := by omega
                subst h; exact hleaf_595
              else
                have h : idx = 596 := by omega
                subst h; exact hleaf_596
            else
              if hlt : idx < 598 then
                have h : idx = 597 := by omega
                subst h; exact hleaf_597
              else
                if hlt : idx < 599 then
                  have h : idx = 598 := by omega
                  subst h; exact hleaf_598
                else
                  have h : idx = 599 := by omega
                  subst h; exact hleaf_599
          else
            if hlt : idx < 603 then
              if hlt : idx < 601 then
                have h : idx = 600 := by omega
                subst h; exact hleaf_600
              else
                if hlt : idx < 602 then
                  have h : idx = 601 := by omega
                  subst h; exact hleaf_601
                else
                  have h : idx = 602 := by omega
                  subst h; exact hleaf_602
            else
              if hlt : idx < 604 then
                have h : idx = 603 := by omega
                subst h; exact hleaf_603
              else
                if hlt : idx < 605 then
                  have h : idx = 604 := by omega
                  subst h; exact hleaf_604
                else
                  have h : idx = 605 := by omega
                  subst h; exact hleaf_605
  else
    if hlt : idx < 649 then
      if hlt : idx < 627 then
        if hlt : idx < 616 then
          if hlt : idx < 611 then
            if hlt : idx < 608 then
              if hlt : idx < 607 then
                have h : idx = 606 := by omega
                subst h; exact hleaf_606
              else
                have h : idx = 607 := by omega
                subst h; exact hleaf_607
            else
              if hlt : idx < 609 then
                have h : idx = 608 := by omega
                subst h; exact hleaf_608
              else
                if hlt : idx < 610 then
                  have h : idx = 609 := by omega
                  subst h; exact hleaf_609
                else
                  have h : idx = 610 := by omega
                  subst h; exact hleaf_610
          else
            if hlt : idx < 613 then
              if hlt : idx < 612 then
                have h : idx = 611 := by omega
                subst h; exact hleaf_611
              else
                have h : idx = 612 := by omega
                subst h; exact hleaf_612
            else
              if hlt : idx < 614 then
                have h : idx = 613 := by omega
                subst h; exact hleaf_613
              else
                if hlt : idx < 615 then
                  have h : idx = 614 := by omega
                  subst h; exact hleaf_614
                else
                  have h : idx = 615 := by omega
                  subst h; exact hleaf_615
        else
          if hlt : idx < 621 then
            if hlt : idx < 618 then
              if hlt : idx < 617 then
                have h : idx = 616 := by omega
                subst h; exact hleaf_616
              else
                have h : idx = 617 := by omega
                subst h; exact hleaf_617
            else
              if hlt : idx < 619 then
                have h : idx = 618 := by omega
                subst h; exact hleaf_618
              else
                if hlt : idx < 620 then
                  have h : idx = 619 := by omega
                  subst h; exact hleaf_619
                else
                  have h : idx = 620 := by omega
                  subst h; exact hleaf_620
          else
            if hlt : idx < 624 then
              if hlt : idx < 622 then
                have h : idx = 621 := by omega
                subst h; exact hleaf_621
              else
                if hlt : idx < 623 then
                  have h : idx = 622 := by omega
                  subst h; exact hleaf_622
                else
                  have h : idx = 623 := by omega
                  subst h; exact hleaf_623
            else
              if hlt : idx < 625 then
                have h : idx = 624 := by omega
                subst h; exact hleaf_624
              else
                if hlt : idx < 626 then
                  have h : idx = 625 := by omega
                  subst h; exact hleaf_625
                else
                  have h : idx = 626 := by omega
                  subst h; exact hleaf_626
      else
        if hlt : idx < 638 then
          if hlt : idx < 632 then
            if hlt : idx < 629 then
              if hlt : idx < 628 then
                have h : idx = 627 := by omega
                subst h; exact hleaf_627
              else
                have h : idx = 628 := by omega
                subst h; exact hleaf_628
            else
              if hlt : idx < 630 then
                have h : idx = 629 := by omega
                subst h; exact hleaf_629
              else
                if hlt : idx < 631 then
                  have h : idx = 630 := by omega
                  subst h; exact hleaf_630
                else
                  have h : idx = 631 := by omega
                  subst h; exact hleaf_631
          else
            if hlt : idx < 635 then
              if hlt : idx < 633 then
                have h : idx = 632 := by omega
                subst h; exact hleaf_632
              else
                if hlt : idx < 634 then
                  have h : idx = 633 := by omega
                  subst h; exact hleaf_633
                else
                  have h : idx = 634 := by omega
                  subst h; exact hleaf_634
            else
              if hlt : idx < 636 then
                have h : idx = 635 := by omega
                subst h; exact hleaf_635
              else
                if hlt : idx < 637 then
                  have h : idx = 636 := by omega
                  subst h; exact hleaf_636
                else
                  have h : idx = 637 := by omega
                  subst h; exact hleaf_637
        else
          if hlt : idx < 643 then
            if hlt : idx < 640 then
              if hlt : idx < 639 then
                have h : idx = 638 := by omega
                subst h; exact hleaf_638
              else
                have h : idx = 639 := by omega
                subst h; exact hleaf_639
            else
              if hlt : idx < 641 then
                have h : idx = 640 := by omega
                subst h; exact hleaf_640
              else
                if hlt : idx < 642 then
                  have h : idx = 641 := by omega
                  subst h; exact hleaf_641
                else
                  have h : idx = 642 := by omega
                  subst h; exact hleaf_642
          else
            if hlt : idx < 646 then
              if hlt : idx < 644 then
                have h : idx = 643 := by omega
                subst h; exact hleaf_643
              else
                if hlt : idx < 645 then
                  have h : idx = 644 := by omega
                  subst h; exact hleaf_644
                else
                  have h : idx = 645 := by omega
                  subst h; exact hleaf_645
            else
              if hlt : idx < 647 then
                have h : idx = 646 := by omega
                subst h; exact hleaf_646
              else
                if hlt : idx < 648 then
                  have h : idx = 647 := by omega
                  subst h; exact hleaf_647
                else
                  have h : idx = 648 := by omega
                  subst h; exact hleaf_648
    else
      if hlt : idx < 671 then
        if hlt : idx < 660 then
          if hlt : idx < 654 then
            if hlt : idx < 651 then
              if hlt : idx < 650 then
                have h : idx = 649 := by omega
                subst h; exact hleaf_649
              else
                have h : idx = 650 := by omega
                subst h; exact hleaf_650
            else
              if hlt : idx < 652 then
                have h : idx = 651 := by omega
                subst h; exact hleaf_651
              else
                if hlt : idx < 653 then
                  have h : idx = 652 := by omega
                  subst h; exact hleaf_652
                else
                  have h : idx = 653 := by omega
                  subst h; exact hleaf_653
          else
            if hlt : idx < 657 then
              if hlt : idx < 655 then
                have h : idx = 654 := by omega
                subst h; exact hleaf_654
              else
                if hlt : idx < 656 then
                  have h : idx = 655 := by omega
                  subst h; exact hleaf_655
                else
                  have h : idx = 656 := by omega
                  subst h; exact hleaf_656
            else
              if hlt : idx < 658 then
                have h : idx = 657 := by omega
                subst h; exact hleaf_657
              else
                if hlt : idx < 659 then
                  have h : idx = 658 := by omega
                  subst h; exact hleaf_658
                else
                  have h : idx = 659 := by omega
                  subst h; exact hleaf_659
        else
          if hlt : idx < 665 then
            if hlt : idx < 662 then
              if hlt : idx < 661 then
                have h : idx = 660 := by omega
                subst h; exact hleaf_660
              else
                have h : idx = 661 := by omega
                subst h; exact hleaf_661
            else
              if hlt : idx < 663 then
                have h : idx = 662 := by omega
                subst h; exact hleaf_662
              else
                if hlt : idx < 664 then
                  have h : idx = 663 := by omega
                  subst h; exact hleaf_663
                else
                  have h : idx = 664 := by omega
                  subst h; exact hleaf_664
          else
            if hlt : idx < 668 then
              if hlt : idx < 666 then
                have h : idx = 665 := by omega
                subst h; exact hleaf_665
              else
                if hlt : idx < 667 then
                  have h : idx = 666 := by omega
                  subst h; exact hleaf_666
                else
                  have h : idx = 667 := by omega
                  subst h; exact hleaf_667
            else
              if hlt : idx < 669 then
                have h : idx = 668 := by omega
                subst h; exact hleaf_668
              else
                if hlt : idx < 670 then
                  have h : idx = 669 := by omega
                  subst h; exact hleaf_669
                else
                  have h : idx = 670 := by omega
                  subst h; exact hleaf_670
      else
        if hlt : idx < 682 then
          if hlt : idx < 676 then
            if hlt : idx < 673 then
              if hlt : idx < 672 then
                have h : idx = 671 := by omega
                subst h; exact hleaf_671
              else
                have h : idx = 672 := by omega
                subst h; exact hleaf_672
            else
              if hlt : idx < 674 then
                have h : idx = 673 := by omega
                subst h; exact hleaf_673
              else
                if hlt : idx < 675 then
                  have h : idx = 674 := by omega
                  subst h; exact hleaf_674
                else
                  have h : idx = 675 := by omega
                  subst h; exact hleaf_675
          else
            if hlt : idx < 679 then
              if hlt : idx < 677 then
                have h : idx = 676 := by omega
                subst h; exact hleaf_676
              else
                if hlt : idx < 678 then
                  have h : idx = 677 := by omega
                  subst h; exact hleaf_677
                else
                  have h : idx = 678 := by omega
                  subst h; exact hleaf_678
            else
              if hlt : idx < 680 then
                have h : idx = 679 := by omega
                subst h; exact hleaf_679
              else
                if hlt : idx < 681 then
                  have h : idx = 680 := by omega
                  subst h; exact hleaf_680
                else
                  have h : idx = 681 := by omega
                  subst h; exact hleaf_681
        else
          if hlt : idx < 687 then
            if hlt : idx < 684 then
              if hlt : idx < 683 then
                have h : idx = 682 := by omega
                subst h; exact hleaf_682
              else
                have h : idx = 683 := by omega
                subst h; exact hleaf_683
            else
              if hlt : idx < 685 then
                have h : idx = 684 := by omega
                subst h; exact hleaf_684
              else
                if hlt : idx < 686 then
                  have h : idx = 685 := by omega
                  subst h; exact hleaf_685
                else
                  have h : idx = 686 := by omega
                  subst h; exact hleaf_686
          else
            if hlt : idx < 690 then
              if hlt : idx < 688 then
                have h : idx = 687 := by omega
                subst h; exact hleaf_687
              else
                if hlt : idx < 689 then
                  have h : idx = 688 := by omega
                  subst h; exact hleaf_688
                else
                  have h : idx = 689 := by omega
                  subst h; exact hleaf_689
            else
              if hlt : idx < 691 then
                have h : idx = 690 := by omega
                subst h; exact hleaf_690
              else
                if hlt : idx < 692 then
                  have h : idx = 691 := by omega
                  subst h; exact hleaf_691
                else
                  have h : idx = 692 := by omega
                  subst h; exact hleaf_692

end SquareSite.Upper.Tile4x5
