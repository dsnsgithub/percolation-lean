import SquareSite.Upper.Tile4x5Witness
import SquareSite.Upper.Tile4x5.OrbCode
import SquareSite.Upper.Tile4x5.TreeB
import SquareSite.Upper.Tile4x5.AllRuns
import SquareSite.Upper.Tile4x5.Chunk0
import SquareSite.Upper.Tile4x5.Chunk1
import SquareSite.Upper.Tile4x5.Chunk2
import SquareSite.Upper.Tile4x5.Chunk3

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace SquareSite.Upper.Tile4x5
open SquareSite SquareSite.Upper.TorusRusso SquareSite.Upper.TileVerifier SquareSite.Upper.TilePartition SquareSite.Upper.TileMaster SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Witness

private theorem hleaf_0 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 0)) =
        ((leafRunsFast 0).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 0 = leafB_0 := rfl
  have hruns : leafRunsFast 0 = leafRuns_0 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_0 2048 _ _ _ _ _ leafRuns_0 leafB_ok_0 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_1 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 1)) =
        ((leafRunsFast 1).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 1 = leafB_1 := rfl
  have hruns : leafRunsFast 1 = leafRuns_1 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_1 2048 _ _ _ _ _ leafRuns_1 leafB_ok_1 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_2 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 2)) =
        ((leafRunsFast 2).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 2 = leafB_2 := rfl
  have hruns : leafRunsFast 2 = leafRuns_2 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_2 2048 _ _ _ _ _ leafRuns_2 leafB_ok_2 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_3 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 3)) =
        ((leafRunsFast 3).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 3 = leafB_3 := rfl
  have hruns : leafRunsFast 3 = leafRuns_3 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_3 2048 _ _ _ _ _ leafRuns_3 leafB_ok_3 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_4 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 4)) =
        ((leafRunsFast 4).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 4 = leafB_4 := rfl
  have hruns : leafRunsFast 4 = leafRuns_4 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_4 2048 _ _ _ _ _ leafRuns_4 leafB_ok_4 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_5 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 5)) =
        ((leafRunsFast 5).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 5 = leafB_5 := rfl
  have hruns : leafRunsFast 5 = leafRuns_5 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_5 2048 _ _ _ _ _ leafRuns_5 leafB_ok_5 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_6 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 6)) =
        ((leafRunsFast 6).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 6 = leafB_6 := rfl
  have hruns : leafRunsFast 6 = leafRuns_6 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_6 2048 _ _ _ _ _ leafRuns_6 leafB_ok_6 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_7 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 7)) =
        ((leafRunsFast 7).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 7 = leafB_7 := rfl
  have hruns : leafRunsFast 7 = leafRuns_7 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_7 2048 _ _ _ _ _ leafRuns_7 leafB_ok_7 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_8 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 8)) =
        ((leafRunsFast 8).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 8 = leafB_8 := rfl
  have hruns : leafRunsFast 8 = leafRuns_8 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_8 2048 _ _ _ _ _ leafRuns_8 leafB_ok_8 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_9 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 9)) =
        ((leafRunsFast 9).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 9 = leafB_9 := rfl
  have hruns : leafRunsFast 9 = leafRuns_9 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_9 2048 _ _ _ _ _ leafRuns_9 leafB_ok_9 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_10 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 10)) =
        ((leafRunsFast 10).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 10 = leafB_10 := rfl
  have hruns : leafRunsFast 10 = leafRuns_10 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_10 2048 _ _ _ _ _ leafRuns_10 leafB_ok_10 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_11 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 11)) =
        ((leafRunsFast 11).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 11 = leafB_11 := rfl
  have hruns : leafRunsFast 11 = leafRuns_11 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_11 2048 _ _ _ _ _ leafRuns_11 leafB_ok_11 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_12 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 12)) =
        ((leafRunsFast 12).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 12 = leafB_12 := rfl
  have hruns : leafRunsFast 12 = leafRuns_12 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_12 2048 _ _ _ _ _ leafRuns_12 leafB_ok_12 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_13 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 13)) =
        ((leafRunsFast 13).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 13 = leafB_13 := rfl
  have hruns : leafRunsFast 13 = leafRuns_13 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_13 2048 _ _ _ _ _ leafRuns_13 leafB_ok_13 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_14 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 14)) =
        ((leafRunsFast 14).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 14 = leafB_14 := rfl
  have hruns : leafRunsFast 14 = leafRuns_14 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_14 2048 _ _ _ _ _ leafRuns_14 leafB_ok_14 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_15 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 15)) =
        ((leafRunsFast 15).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 15 = leafB_15 := rfl
  have hruns : leafRunsFast 15 = leafRuns_15 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_15 2048 _ _ _ _ _ leafRuns_15 leafB_ok_15 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_16 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 16)) =
        ((leafRunsFast 16).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 16 = leafB_16 := rfl
  have hruns : leafRunsFast 16 = leafRuns_16 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_16 2048 _ _ _ _ _ leafRuns_16 leafB_ok_16 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_17 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 17)) =
        ((leafRunsFast 17).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 17 = leafB_17 := rfl
  have hruns : leafRunsFast 17 = leafRuns_17 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_17 2048 _ _ _ _ _ leafRuns_17 leafB_ok_17 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_18 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 18)) =
        ((leafRunsFast 18).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 18 = leafB_18 := rfl
  have hruns : leafRunsFast 18 = leafRuns_18 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_18 2048 _ _ _ _ _ leafRuns_18 leafB_ok_18 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_19 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 19)) =
        ((leafRunsFast 19).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 19 = leafB_19 := rfl
  have hruns : leafRunsFast 19 = leafRuns_19 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_19 2048 _ _ _ _ _ leafRuns_19 leafB_ok_19 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_20 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 20)) =
        ((leafRunsFast 20).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 20 = leafB_20 := rfl
  have hruns : leafRunsFast 20 = leafRuns_20 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_20 2048 _ _ _ _ _ leafRuns_20 leafB_ok_20 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_21 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 21)) =
        ((leafRunsFast 21).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 21 = leafB_21 := rfl
  have hruns : leafRunsFast 21 = leafRuns_21 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_21 2048 _ _ _ _ _ leafRuns_21 leafB_ok_21 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_22 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 22)) =
        ((leafRunsFast 22).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 22 = leafB_22 := rfl
  have hruns : leafRunsFast 22 = leafRuns_22 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_22 2048 _ _ _ _ _ leafRuns_22 leafB_ok_22 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_23 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 23)) =
        ((leafRunsFast 23).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 23 = leafB_23 := rfl
  have hruns : leafRunsFast 23 = leafRuns_23 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_23 2048 _ _ _ _ _ leafRuns_23 leafB_ok_23 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_24 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 24)) =
        ((leafRunsFast 24).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 24 = leafB_24 := rfl
  have hruns : leafRunsFast 24 = leafRuns_24 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_24 2048 _ _ _ _ _ leafRuns_24 leafB_ok_24 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_25 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 25)) =
        ((leafRunsFast 25).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 25 = leafB_25 := rfl
  have hruns : leafRunsFast 25 = leafRuns_25 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_25 2048 _ _ _ _ _ leafRuns_25 leafB_ok_25 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_26 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 26)) =
        ((leafRunsFast 26).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 26 = leafB_26 := rfl
  have hruns : leafRunsFast 26 = leafRuns_26 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_26 2048 _ _ _ _ _ leafRuns_26 leafB_ok_26 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_27 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 27)) =
        ((leafRunsFast 27).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 27 = leafB_27 := rfl
  have hruns : leafRunsFast 27 = leafRuns_27 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_27 2048 _ _ _ _ _ leafRuns_27 leafB_ok_27 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_28 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 28)) =
        ((leafRunsFast 28).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 28 = leafB_28 := rfl
  have hruns : leafRunsFast 28 = leafRuns_28 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_28 2048 _ _ _ _ _ leafRuns_28 leafB_ok_28 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_29 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 29)) =
        ((leafRunsFast 29).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 29 = leafB_29 := rfl
  have hruns : leafRunsFast 29 = leafRuns_29 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_29 2048 _ _ _ _ _ leafRuns_29 leafB_ok_29 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_30 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 30)) =
        ((leafRunsFast 30).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 30 = leafB_30 := rfl
  have hruns : leafRunsFast 30 = leafRuns_30 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_30 2048 _ _ _ _ _ leafRuns_30 leafB_ok_30 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_31 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 31)) =
        ((leafRunsFast 31).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 31 = leafB_31 := rfl
  have hruns : leafRunsFast 31 = leafRuns_31 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_31 2048 _ _ _ _ _ leafRuns_31 leafB_ok_31 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_32 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 32)) =
        ((leafRunsFast 32).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 32 = leafB_32 := rfl
  have hruns : leafRunsFast 32 = leafRuns_32 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_32 2048 _ _ _ _ _ leafRuns_32 leafB_ok_32 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_33 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 33)) =
        ((leafRunsFast 33).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 33 = leafB_33 := rfl
  have hruns : leafRunsFast 33 = leafRuns_33 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_33 2048 _ _ _ _ _ leafRuns_33 leafB_ok_33 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_34 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 34)) =
        ((leafRunsFast 34).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 34 = leafB_34 := rfl
  have hruns : leafRunsFast 34 = leafRuns_34 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_34 2048 _ _ _ _ _ leafRuns_34 leafB_ok_34 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_35 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 35)) =
        ((leafRunsFast 35).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 35 = leafB_35 := rfl
  have hruns : leafRunsFast 35 = leafRuns_35 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_35 2048 _ _ _ _ _ leafRuns_35 leafB_ok_35 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_36 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 36)) =
        ((leafRunsFast 36).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 36 = leafB_36 := rfl
  have hruns : leafRunsFast 36 = leafRuns_36 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_36 2048 _ _ _ _ _ leafRuns_36 leafB_ok_36 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_37 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 37)) =
        ((leafRunsFast 37).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 37 = leafB_37 := rfl
  have hruns : leafRunsFast 37 = leafRuns_37 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_37 2048 _ _ _ _ _ leafRuns_37 leafB_ok_37 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_38 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 38)) =
        ((leafRunsFast 38).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 38 = leafB_38 := rfl
  have hruns : leafRunsFast 38 = leafRuns_38 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_38 2048 _ _ _ _ _ leafRuns_38 leafB_ok_38 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_39 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 39)) =
        ((leafRunsFast 39).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 39 = leafB_39 := rfl
  have hruns : leafRunsFast 39 = leafRuns_39 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_39 2048 _ _ _ _ _ leafRuns_39 leafB_ok_39 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_40 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 40)) =
        ((leafRunsFast 40).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 40 = leafB_40 := rfl
  have hruns : leafRunsFast 40 = leafRuns_40 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_40 2048 _ _ _ _ _ leafRuns_40 leafB_ok_40 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_41 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 41)) =
        ((leafRunsFast 41).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 41 = leafB_41 := rfl
  have hruns : leafRunsFast 41 = leafRuns_41 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_41 2048 _ _ _ _ _ leafRuns_41 leafB_ok_41 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_42 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 42)) =
        ((leafRunsFast 42).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 42 = leafB_42 := rfl
  have hruns : leafRunsFast 42 = leafRuns_42 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_42 2048 _ _ _ _ _ leafRuns_42 leafB_ok_42 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_43 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 43)) =
        ((leafRunsFast 43).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 43 = leafB_43 := rfl
  have hruns : leafRunsFast 43 = leafRuns_43 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_43 2048 _ _ _ _ _ leafRuns_43 leafB_ok_43 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_44 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 44)) =
        ((leafRunsFast 44).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 44 = leafB_44 := rfl
  have hruns : leafRunsFast 44 = leafRuns_44 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_44 2048 _ _ _ _ _ leafRuns_44 leafB_ok_44 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_45 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 45)) =
        ((leafRunsFast 45).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 45 = leafB_45 := rfl
  have hruns : leafRunsFast 45 = leafRuns_45 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_45 2048 _ _ _ _ _ leafRuns_45 leafB_ok_45 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_46 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 46)) =
        ((leafRunsFast 46).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 46 = leafB_46 := rfl
  have hruns : leafRunsFast 46 = leafRuns_46 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_46 2048 _ _ _ _ _ leafRuns_46 leafB_ok_46 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_47 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 47)) =
        ((leafRunsFast 47).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 47 = leafB_47 := rfl
  have hruns : leafRunsFast 47 = leafRuns_47 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_47 2048 _ _ _ _ _ leafRuns_47 leafB_ok_47 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_48 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 48)) =
        ((leafRunsFast 48).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 48 = leafB_48 := rfl
  have hruns : leafRunsFast 48 = leafRuns_48 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_48 2048 _ _ _ _ _ leafRuns_48 leafB_ok_48 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_49 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 49)) =
        ((leafRunsFast 49).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 49 = leafB_49 := rfl
  have hruns : leafRunsFast 49 = leafRuns_49 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_49 2048 _ _ _ _ _ leafRuns_49 leafB_ok_49 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_50 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 50)) =
        ((leafRunsFast 50).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 50 = leafB_50 := rfl
  have hruns : leafRunsFast 50 = leafRuns_50 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_50 2048 _ _ _ _ _ leafRuns_50 leafB_ok_50 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_51 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 51)) =
        ((leafRunsFast 51).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 51 = leafB_51 := rfl
  have hruns : leafRunsFast 51 = leafRuns_51 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_51 2048 _ _ _ _ _ leafRuns_51 leafB_ok_51 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_52 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 52)) =
        ((leafRunsFast 52).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 52 = leafB_52 := rfl
  have hruns : leafRunsFast 52 = leafRuns_52 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_52 2048 _ _ _ _ _ leafRuns_52 leafB_ok_52 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_53 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 53)) =
        ((leafRunsFast 53).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 53 = leafB_53 := rfl
  have hruns : leafRunsFast 53 = leafRuns_53 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_53 2048 _ _ _ _ _ leafRuns_53 leafB_ok_53 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_54 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 54)) =
        ((leafRunsFast 54).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 54 = leafB_54 := rfl
  have hruns : leafRunsFast 54 = leafRuns_54 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_54 2048 _ _ _ _ _ leafRuns_54 leafB_ok_54 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_55 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 55)) =
        ((leafRunsFast 55).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 55 = leafB_55 := rfl
  have hruns : leafRunsFast 55 = leafRuns_55 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_55 2048 _ _ _ _ _ leafRuns_55 leafB_ok_55 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_56 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 56)) =
        ((leafRunsFast 56).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 56 = leafB_56 := rfl
  have hruns : leafRunsFast 56 = leafRuns_56 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_56 2048 _ _ _ _ _ leafRuns_56 leafB_ok_56 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_57 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 57)) =
        ((leafRunsFast 57).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 57 = leafB_57 := rfl
  have hruns : leafRunsFast 57 = leafRuns_57 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_57 2048 _ _ _ _ _ leafRuns_57 leafB_ok_57 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_58 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 58)) =
        ((leafRunsFast 58).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 58 = leafB_58 := rfl
  have hruns : leafRunsFast 58 = leafRuns_58 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_58 2048 _ _ _ _ _ leafRuns_58 leafB_ok_58 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_59 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 59)) =
        ((leafRunsFast 59).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 59 = leafB_59 := rfl
  have hruns : leafRunsFast 59 = leafRuns_59 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_59 2048 _ _ _ _ _ leafRuns_59 leafB_ok_59 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_60 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 60)) =
        ((leafRunsFast 60).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 60 = leafB_60 := rfl
  have hruns : leafRunsFast 60 = leafRuns_60 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_60 2048 _ _ _ _ _ leafRuns_60 leafB_ok_60 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_61 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 61)) =
        ((leafRunsFast 61).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 61 = leafB_61 := rfl
  have hruns : leafRunsFast 61 = leafRuns_61 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_61 2048 _ _ _ _ _ leafRuns_61 leafB_ok_61 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_62 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 62)) =
        ((leafRunsFast 62).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 62 = leafB_62 := rfl
  have hruns : leafRunsFast 62 = leafRuns_62 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_62 2048 _ _ _ _ _ leafRuns_62 leafB_ok_62 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_63 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 63)) =
        ((leafRunsFast 63).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 63 = leafB_63 := rfl
  have hruns : leafRunsFast 63 = leafRuns_63 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_63 2048 _ _ _ _ _ leafRuns_63 leafB_ok_63 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_64 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 64)) =
        ((leafRunsFast 64).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 64 = leafB_64 := rfl
  have hruns : leafRunsFast 64 = leafRuns_64 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_64 2048 _ _ _ _ _ leafRuns_64 leafB_ok_64 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_65 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 65)) =
        ((leafRunsFast 65).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 65 = leafB_65 := rfl
  have hruns : leafRunsFast 65 = leafRuns_65 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_65 2048 _ _ _ _ _ leafRuns_65 leafB_ok_65 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_66 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 66)) =
        ((leafRunsFast 66).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 66 = leafB_66 := rfl
  have hruns : leafRunsFast 66 = leafRuns_66 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_66 2048 _ _ _ _ _ leafRuns_66 leafB_ok_66 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_67 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 67)) =
        ((leafRunsFast 67).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 67 = leafB_67 := rfl
  have hruns : leafRunsFast 67 = leafRuns_67 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_67 2048 _ _ _ _ _ leafRuns_67 leafB_ok_67 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_68 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 68)) =
        ((leafRunsFast 68).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 68 = leafB_68 := rfl
  have hruns : leafRunsFast 68 = leafRuns_68 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_68 2048 _ _ _ _ _ leafRuns_68 leafB_ok_68 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_69 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 69)) =
        ((leafRunsFast 69).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 69 = leafB_69 := rfl
  have hruns : leafRunsFast 69 = leafRuns_69 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_69 2048 _ _ _ _ _ leafRuns_69 leafB_ok_69 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_70 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 70)) =
        ((leafRunsFast 70).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 70 = leafB_70 := rfl
  have hruns : leafRunsFast 70 = leafRuns_70 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_70 2048 _ _ _ _ _ leafRuns_70 leafB_ok_70 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_71 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 71)) =
        ((leafRunsFast 71).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 71 = leafB_71 := rfl
  have hruns : leafRunsFast 71 = leafRuns_71 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_71 2048 _ _ _ _ _ leafRuns_71 leafB_ok_71 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_72 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 72)) =
        ((leafRunsFast 72).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 72 = leafB_72 := rfl
  have hruns : leafRunsFast 72 = leafRuns_72 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_72 2048 _ _ _ _ _ leafRuns_72 leafB_ok_72 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_73 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 73)) =
        ((leafRunsFast 73).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 73 = leafB_73 := rfl
  have hruns : leafRunsFast 73 = leafRuns_73 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_73 2048 _ _ _ _ _ leafRuns_73 leafB_ok_73 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_74 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 74)) =
        ((leafRunsFast 74).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 74 = leafB_74 := rfl
  have hruns : leafRunsFast 74 = leafRuns_74 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_74 2048 _ _ _ _ _ leafRuns_74 leafB_ok_74 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_75 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 75)) =
        ((leafRunsFast 75).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 75 = leafB_75 := rfl
  have hruns : leafRunsFast 75 = leafRuns_75 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_75 2048 _ _ _ _ _ leafRuns_75 leafB_ok_75 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_76 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 76)) =
        ((leafRunsFast 76).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 76 = leafB_76 := rfl
  have hruns : leafRunsFast 76 = leafRuns_76 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_76 2048 _ _ _ _ _ leafRuns_76 leafB_ok_76 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_77 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 77)) =
        ((leafRunsFast 77).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 77 = leafB_77 := rfl
  have hruns : leafRunsFast 77 = leafRuns_77 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_77 2048 _ _ _ _ _ leafRuns_77 leafB_ok_77 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_78 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 78)) =
        ((leafRunsFast 78).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 78 = leafB_78 := rfl
  have hruns : leafRunsFast 78 = leafRuns_78 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_78 2048 _ _ _ _ _ leafRuns_78 leafB_ok_78 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_79 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 79)) =
        ((leafRunsFast 79).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 79 = leafB_79 := rfl
  have hruns : leafRunsFast 79 = leafRuns_79 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_79 2048 _ _ _ _ _ leafRuns_79 leafB_ok_79 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_80 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 80)) =
        ((leafRunsFast 80).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 80 = leafB_80 := rfl
  have hruns : leafRunsFast 80 = leafRuns_80 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_80 2048 _ _ _ _ _ leafRuns_80 leafB_ok_80 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_81 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 81)) =
        ((leafRunsFast 81).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 81 = leafB_81 := rfl
  have hruns : leafRunsFast 81 = leafRuns_81 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_81 2048 _ _ _ _ _ leafRuns_81 leafB_ok_81 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_82 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 82)) =
        ((leafRunsFast 82).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 82 = leafB_82 := rfl
  have hruns : leafRunsFast 82 = leafRuns_82 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_82 2048 _ _ _ _ _ leafRuns_82 leafB_ok_82 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_83 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 83)) =
        ((leafRunsFast 83).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 83 = leafB_83 := rfl
  have hruns : leafRunsFast 83 = leafRuns_83 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_83 2048 _ _ _ _ _ leafRuns_83 leafB_ok_83 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_84 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 84)) =
        ((leafRunsFast 84).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 84 = leafB_84 := rfl
  have hruns : leafRunsFast 84 = leafRuns_84 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_84 2048 _ _ _ _ _ leafRuns_84 leafB_ok_84 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_85 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 85)) =
        ((leafRunsFast 85).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 85 = leafB_85 := rfl
  have hruns : leafRunsFast 85 = leafRuns_85 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_85 2048 _ _ _ _ _ leafRuns_85 leafB_ok_85 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_86 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 86)) =
        ((leafRunsFast 86).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 86 = leafB_86 := rfl
  have hruns : leafRunsFast 86 = leafRuns_86 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_86 2048 _ _ _ _ _ leafRuns_86 leafB_ok_86 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_87 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 87)) =
        ((leafRunsFast 87).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 87 = leafB_87 := rfl
  have hruns : leafRunsFast 87 = leafRuns_87 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_87 2048 _ _ _ _ _ leafRuns_87 leafB_ok_87 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_88 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 88)) =
        ((leafRunsFast 88).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 88 = leafB_88 := rfl
  have hruns : leafRunsFast 88 = leafRuns_88 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_88 2048 _ _ _ _ _ leafRuns_88 leafB_ok_88 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_89 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 89)) =
        ((leafRunsFast 89).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 89 = leafB_89 := rfl
  have hruns : leafRunsFast 89 = leafRuns_89 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_89 2048 _ _ _ _ _ leafRuns_89 leafB_ok_89 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_90 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 90)) =
        ((leafRunsFast 90).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 90 = leafB_90 := rfl
  have hruns : leafRunsFast 90 = leafRuns_90 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_90 2048 _ _ _ _ _ leafRuns_90 leafB_ok_90 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_91 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 91)) =
        ((leafRunsFast 91).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 91 = leafB_91 := rfl
  have hruns : leafRunsFast 91 = leafRuns_91 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_91 2048 _ _ _ _ _ leafRuns_91 leafB_ok_91 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_92 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 92)) =
        ((leafRunsFast 92).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 92 = leafB_92 := rfl
  have hruns : leafRunsFast 92 = leafRuns_92 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_92 2048 _ _ _ _ _ leafRuns_92 leafB_ok_92 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_93 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 93)) =
        ((leafRunsFast 93).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 93 = leafB_93 := rfl
  have hruns : leafRunsFast 93 = leafRuns_93 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_93 2048 _ _ _ _ _ leafRuns_93 leafB_ok_93 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_94 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 94)) =
        ((leafRunsFast 94).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 94 = leafB_94 := rfl
  have hruns : leafRunsFast 94 = leafRuns_94 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_94 2048 _ _ _ _ _ leafRuns_94 leafB_ok_94 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_95 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 95)) =
        ((leafRunsFast 95).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 95 = leafB_95 := rfl
  have hruns : leafRunsFast 95 = leafRuns_95 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_95 2048 _ _ _ _ _ leafRuns_95 leafB_ok_95 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_96 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 96)) =
        ((leafRunsFast 96).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 96 = leafB_96 := rfl
  have hruns : leafRunsFast 96 = leafRuns_96 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_96 2048 _ _ _ _ _ leafRuns_96 leafB_ok_96 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_97 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 97)) =
        ((leafRunsFast 97).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 97 = leafB_97 := rfl
  have hruns : leafRunsFast 97 = leafRuns_97 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_97 2048 _ _ _ _ _ leafRuns_97 leafB_ok_97 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_98 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 98)) =
        ((leafRunsFast 98).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 98 = leafB_98 := rfl
  have hruns : leafRunsFast 98 = leafRuns_98 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_98 2048 _ _ _ _ _ leafRuns_98 leafB_ok_98 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_99 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 99)) =
        ((leafRunsFast 99).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 99 = leafB_99 := rfl
  have hruns : leafRunsFast 99 = leafRuns_99 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_99 2048 _ _ _ _ _ leafRuns_99 leafB_ok_99 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_100 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 100)) =
        ((leafRunsFast 100).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 100 = leafB_100 := rfl
  have hruns : leafRunsFast 100 = leafRuns_100 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_100 2048 _ _ _ _ _ leafRuns_100 leafB_ok_100 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_101 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 101)) =
        ((leafRunsFast 101).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 101 = leafB_101 := rfl
  have hruns : leafRunsFast 101 = leafRuns_101 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_101 2048 _ _ _ _ _ leafRuns_101 leafB_ok_101 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_102 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 102)) =
        ((leafRunsFast 102).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 102 = leafB_102 := rfl
  have hruns : leafRunsFast 102 = leafRuns_102 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_102 2048 _ _ _ _ _ leafRuns_102 leafB_ok_102 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_103 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 103)) =
        ((leafRunsFast 103).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 103 = leafB_103 := rfl
  have hruns : leafRunsFast 103 = leafRuns_103 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_103 2048 _ _ _ _ _ leafRuns_103 leafB_ok_103 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_104 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 104)) =
        ((leafRunsFast 104).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 104 = leafB_104 := rfl
  have hruns : leafRunsFast 104 = leafRuns_104 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_104 2048 _ _ _ _ _ leafRuns_104 leafB_ok_104 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_105 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 105)) =
        ((leafRunsFast 105).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 105 = leafB_105 := rfl
  have hruns : leafRunsFast 105 = leafRuns_105 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_105 2048 _ _ _ _ _ leafRuns_105 leafB_ok_105 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_106 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 106)) =
        ((leafRunsFast 106).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 106 = leafB_106 := rfl
  have hruns : leafRunsFast 106 = leafRuns_106 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_106 2048 _ _ _ _ _ leafRuns_106 leafB_ok_106 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_107 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 107)) =
        ((leafRunsFast 107).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 107 = leafB_107 := rfl
  have hruns : leafRunsFast 107 = leafRuns_107 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_107 2048 _ _ _ _ _ leafRuns_107 leafB_ok_107 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_108 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 108)) =
        ((leafRunsFast 108).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 108 = leafB_108 := rfl
  have hruns : leafRunsFast 108 = leafRuns_108 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_108 2048 _ _ _ _ _ leafRuns_108 leafB_ok_108 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_109 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 109)) =
        ((leafRunsFast 109).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 109 = leafB_109 := rfl
  have hruns : leafRunsFast 109 = leafRuns_109 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_109 2048 _ _ _ _ _ leafRuns_109 leafB_ok_109 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_110 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 110)) =
        ((leafRunsFast 110).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 110 = leafB_110 := rfl
  have hruns : leafRunsFast 110 = leafRuns_110 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_110 2048 _ _ _ _ _ leafRuns_110 leafB_ok_110 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_111 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 111)) =
        ((leafRunsFast 111).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 111 = leafB_111 := rfl
  have hruns : leafRunsFast 111 = leafRuns_111 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_111 2048 _ _ _ _ _ leafRuns_111 leafB_ok_111 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_112 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 112)) =
        ((leafRunsFast 112).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 112 = leafB_112 := rfl
  have hruns : leafRunsFast 112 = leafRuns_112 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_112 2048 _ _ _ _ _ leafRuns_112 leafB_ok_112 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_113 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 113)) =
        ((leafRunsFast 113).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 113 = leafB_113 := rfl
  have hruns : leafRunsFast 113 = leafRuns_113 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_113 2048 _ _ _ _ _ leafRuns_113 leafB_ok_113 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_114 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 114)) =
        ((leafRunsFast 114).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 114 = leafB_114 := rfl
  have hruns : leafRunsFast 114 = leafRuns_114 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_114 2048 _ _ _ _ _ leafRuns_114 leafB_ok_114 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_115 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 115)) =
        ((leafRunsFast 115).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 115 = leafB_115 := rfl
  have hruns : leafRunsFast 115 = leafRuns_115 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_115 2048 _ _ _ _ _ leafRuns_115 leafB_ok_115 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_116 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 116)) =
        ((leafRunsFast 116).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 116 = leafB_116 := rfl
  have hruns : leafRunsFast 116 = leafRuns_116 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_116 2048 _ _ _ _ _ leafRuns_116 leafB_ok_116 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_117 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 117)) =
        ((leafRunsFast 117).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 117 = leafB_117 := rfl
  have hruns : leafRunsFast 117 = leafRuns_117 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_117 2048 _ _ _ _ _ leafRuns_117 leafB_ok_117 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_118 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 118)) =
        ((leafRunsFast 118).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 118 = leafB_118 := rfl
  have hruns : leafRunsFast 118 = leafRuns_118 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_118 2048 _ _ _ _ _ leafRuns_118 leafB_ok_118 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_119 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 119)) =
        ((leafRunsFast 119).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 119 = leafB_119 := rfl
  have hruns : leafRunsFast 119 = leafRuns_119 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_119 2048 _ _ _ _ _ leafRuns_119 leafB_ok_119 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_120 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 120)) =
        ((leafRunsFast 120).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 120 = leafB_120 := rfl
  have hruns : leafRunsFast 120 = leafRuns_120 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_120 2048 _ _ _ _ _ leafRuns_120 leafB_ok_120 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_121 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 121)) =
        ((leafRunsFast 121).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 121 = leafB_121 := rfl
  have hruns : leafRunsFast 121 = leafRuns_121 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_121 2048 _ _ _ _ _ leafRuns_121 leafB_ok_121 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_122 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 122)) =
        ((leafRunsFast 122).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 122 = leafB_122 := rfl
  have hruns : leafRunsFast 122 = leafRuns_122 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_122 2048 _ _ _ _ _ leafRuns_122 leafB_ok_122 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_123 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 123)) =
        ((leafRunsFast 123).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 123 = leafB_123 := rfl
  have hruns : leafRunsFast 123 = leafRuns_123 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_123 2048 _ _ _ _ _ leafRuns_123 leafB_ok_123 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_124 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 124)) =
        ((leafRunsFast 124).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 124 = leafB_124 := rfl
  have hruns : leafRunsFast 124 = leafRuns_124 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_124 2048 _ _ _ _ _ leafRuns_124 leafB_ok_124 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_125 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 125)) =
        ((leafRunsFast 125).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 125 = leafB_125 := rfl
  have hruns : leafRunsFast 125 = leafRuns_125 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_125 2048 _ _ _ _ _ leafRuns_125 leafB_ok_125 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_126 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 126)) =
        ((leafRunsFast 126).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 126 = leafB_126 := rfl
  have hruns : leafRunsFast 126 = leafRuns_126 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_126 2048 _ _ _ _ _ leafRuns_126 leafB_ok_126 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_127 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 127)) =
        ((leafRunsFast 127).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 127 = leafB_127 := rfl
  have hruns : leafRunsFast 127 = leafRuns_127 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_127 2048 _ _ _ _ _ leafRuns_127 leafB_ok_127 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_128 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 128)) =
        ((leafRunsFast 128).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 128 = leafB_128 := rfl
  have hruns : leafRunsFast 128 = leafRuns_128 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_128 2048 _ _ _ _ _ leafRuns_128 leafB_ok_128 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_129 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 129)) =
        ((leafRunsFast 129).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 129 = leafB_129 := rfl
  have hruns : leafRunsFast 129 = leafRuns_129 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_129 2048 _ _ _ _ _ leafRuns_129 leafB_ok_129 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_130 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 130)) =
        ((leafRunsFast 130).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 130 = leafB_130 := rfl
  have hruns : leafRunsFast 130 = leafRuns_130 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_130 2048 _ _ _ _ _ leafRuns_130 leafB_ok_130 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_131 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 131)) =
        ((leafRunsFast 131).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 131 = leafB_131 := rfl
  have hruns : leafRunsFast 131 = leafRuns_131 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_131 2048 _ _ _ _ _ leafRuns_131 leafB_ok_131 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_132 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 132)) =
        ((leafRunsFast 132).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 132 = leafB_132 := rfl
  have hruns : leafRunsFast 132 = leafRuns_132 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_132 2048 _ _ _ _ _ leafRuns_132 leafB_ok_132 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_133 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 133)) =
        ((leafRunsFast 133).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 133 = leafB_133 := rfl
  have hruns : leafRunsFast 133 = leafRuns_133 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_133 2048 _ _ _ _ _ leafRuns_133 leafB_ok_133 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_134 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 134)) =
        ((leafRunsFast 134).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 134 = leafB_134 := rfl
  have hruns : leafRunsFast 134 = leafRuns_134 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_134 2048 _ _ _ _ _ leafRuns_134 leafB_ok_134 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_135 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 135)) =
        ((leafRunsFast 135).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 135 = leafB_135 := rfl
  have hruns : leafRunsFast 135 = leafRuns_135 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_135 2048 _ _ _ _ _ leafRuns_135 leafB_ok_135 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_136 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 136)) =
        ((leafRunsFast 136).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 136 = leafB_136 := rfl
  have hruns : leafRunsFast 136 = leafRuns_136 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_136 2048 _ _ _ _ _ leafRuns_136 leafB_ok_136 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_137 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 137)) =
        ((leafRunsFast 137).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 137 = leafB_137 := rfl
  have hruns : leafRunsFast 137 = leafRuns_137 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_137 2048 _ _ _ _ _ leafRuns_137 leafB_ok_137 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_138 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 138)) =
        ((leafRunsFast 138).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 138 = leafB_138 := rfl
  have hruns : leafRunsFast 138 = leafRuns_138 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_138 2048 _ _ _ _ _ leafRuns_138 leafB_ok_138 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_139 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 139)) =
        ((leafRunsFast 139).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 139 = leafB_139 := rfl
  have hruns : leafRunsFast 139 = leafRuns_139 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_139 2048 _ _ _ _ _ leafRuns_139 leafB_ok_139 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_140 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 140)) =
        ((leafRunsFast 140).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 140 = leafB_140 := rfl
  have hruns : leafRunsFast 140 = leafRuns_140 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_140 2048 _ _ _ _ _ leafRuns_140 leafB_ok_140 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_141 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 141)) =
        ((leafRunsFast 141).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 141 = leafB_141 := rfl
  have hruns : leafRunsFast 141 = leafRuns_141 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_141 2048 _ _ _ _ _ leafRuns_141 leafB_ok_141 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_142 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 142)) =
        ((leafRunsFast 142).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 142 = leafB_142 := rfl
  have hruns : leafRunsFast 142 = leafRuns_142 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_142 2048 _ _ _ _ _ leafRuns_142 leafB_ok_142 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_143 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 143)) =
        ((leafRunsFast 143).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 143 = leafB_143 := rfl
  have hruns : leafRunsFast 143 = leafRuns_143 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_143 2048 _ _ _ _ _ leafRuns_143 leafB_ok_143 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_144 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 144)) =
        ((leafRunsFast 144).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 144 = leafB_144 := rfl
  have hruns : leafRunsFast 144 = leafRuns_144 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_144 2048 _ _ _ _ _ leafRuns_144 leafB_ok_144 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_145 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 145)) =
        ((leafRunsFast 145).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 145 = leafB_145 := rfl
  have hruns : leafRunsFast 145 = leafRuns_145 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_145 2048 _ _ _ _ _ leafRuns_145 leafB_ok_145 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_146 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 146)) =
        ((leafRunsFast 146).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 146 = leafB_146 := rfl
  have hruns : leafRunsFast 146 = leafRuns_146 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_146 2048 _ _ _ _ _ leafRuns_146 leafB_ok_146 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_147 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 147)) =
        ((leafRunsFast 147).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 147 = leafB_147 := rfl
  have hruns : leafRunsFast 147 = leafRuns_147 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_147 2048 _ _ _ _ _ leafRuns_147 leafB_ok_147 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_148 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 148)) =
        ((leafRunsFast 148).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 148 = leafB_148 := rfl
  have hruns : leafRunsFast 148 = leafRuns_148 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_148 2048 _ _ _ _ _ leafRuns_148 leafB_ok_148 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_149 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 149)) =
        ((leafRunsFast 149).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 149 = leafB_149 := rfl
  have hruns : leafRunsFast 149 = leafRuns_149 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_149 2048 _ _ _ _ _ leafRuns_149 leafB_ok_149 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_150 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 150)) =
        ((leafRunsFast 150).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 150 = leafB_150 := rfl
  have hruns : leafRunsFast 150 = leafRuns_150 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_150 2048 _ _ _ _ _ leafRuns_150 leafB_ok_150 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_151 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 151)) =
        ((leafRunsFast 151).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 151 = leafB_151 := rfl
  have hruns : leafRunsFast 151 = leafRuns_151 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_151 2048 _ _ _ _ _ leafRuns_151 leafB_ok_151 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_152 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 152)) =
        ((leafRunsFast 152).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 152 = leafB_152 := rfl
  have hruns : leafRunsFast 152 = leafRuns_152 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_152 2048 _ _ _ _ _ leafRuns_152 leafB_ok_152 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_153 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 153)) =
        ((leafRunsFast 153).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 153 = leafB_153 := rfl
  have hruns : leafRunsFast 153 = leafRuns_153 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_153 2048 _ _ _ _ _ leafRuns_153 leafB_ok_153 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_154 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 154)) =
        ((leafRunsFast 154).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 154 = leafB_154 := rfl
  have hruns : leafRunsFast 154 = leafRuns_154 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_154 2048 _ _ _ _ _ leafRuns_154 leafB_ok_154 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_155 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 155)) =
        ((leafRunsFast 155).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 155 = leafB_155 := rfl
  have hruns : leafRunsFast 155 = leafRuns_155 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_155 2048 _ _ _ _ _ leafRuns_155 leafB_ok_155 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_156 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 156)) =
        ((leafRunsFast 156).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 156 = leafB_156 := rfl
  have hruns : leafRunsFast 156 = leafRuns_156 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_156 2048 _ _ _ _ _ leafRuns_156 leafB_ok_156 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_157 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 157)) =
        ((leafRunsFast 157).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 157 = leafB_157 := rfl
  have hruns : leafRunsFast 157 = leafRuns_157 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_157 2048 _ _ _ _ _ leafRuns_157 leafB_ok_157 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_158 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 158)) =
        ((leafRunsFast 158).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 158 = leafB_158 := rfl
  have hruns : leafRunsFast 158 = leafRuns_158 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_158 2048 _ _ _ _ _ leafRuns_158 leafB_ok_158 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_159 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 159)) =
        ((leafRunsFast 159).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 159 = leafB_159 := rfl
  have hruns : leafRunsFast 159 = leafRuns_159 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_159 2048 _ _ _ _ _ leafRuns_159 leafB_ok_159 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_160 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 160)) =
        ((leafRunsFast 160).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 160 = leafB_160 := rfl
  have hruns : leafRunsFast 160 = leafRuns_160 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_160 2048 _ _ _ _ _ leafRuns_160 leafB_ok_160 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_161 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 161)) =
        ((leafRunsFast 161).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 161 = leafB_161 := rfl
  have hruns : leafRunsFast 161 = leafRuns_161 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_161 2048 _ _ _ _ _ leafRuns_161 leafB_ok_161 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_162 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 162)) =
        ((leafRunsFast 162).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 162 = leafB_162 := rfl
  have hruns : leafRunsFast 162 = leafRuns_162 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_162 2048 _ _ _ _ _ leafRuns_162 leafB_ok_162 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_163 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 163)) =
        ((leafRunsFast 163).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 163 = leafB_163 := rfl
  have hruns : leafRunsFast 163 = leafRuns_163 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_163 2048 _ _ _ _ _ leafRuns_163 leafB_ok_163 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_164 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 164)) =
        ((leafRunsFast 164).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 164 = leafB_164 := rfl
  have hruns : leafRunsFast 164 = leafRuns_164 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_164 2048 _ _ _ _ _ leafRuns_164 leafB_ok_164 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_165 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 165)) =
        ((leafRunsFast 165).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 165 = leafB_165 := rfl
  have hruns : leafRunsFast 165 = leafRuns_165 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_165 2048 _ _ _ _ _ leafRuns_165 leafB_ok_165 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_166 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 166)) =
        ((leafRunsFast 166).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 166 = leafB_166 := rfl
  have hruns : leafRunsFast 166 = leafRuns_166 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_166 2048 _ _ _ _ _ leafRuns_166 leafB_ok_166 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_167 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 167)) =
        ((leafRunsFast 167).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 167 = leafB_167 := rfl
  have hruns : leafRunsFast 167 = leafRuns_167 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_167 2048 _ _ _ _ _ leafRuns_167 leafB_ok_167 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_168 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 168)) =
        ((leafRunsFast 168).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 168 = leafB_168 := rfl
  have hruns : leafRunsFast 168 = leafRuns_168 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_168 2048 _ _ _ _ _ leafRuns_168 leafB_ok_168 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_169 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 169)) =
        ((leafRunsFast 169).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 169 = leafB_169 := rfl
  have hruns : leafRunsFast 169 = leafRuns_169 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_169 2048 _ _ _ _ _ leafRuns_169 leafB_ok_169 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_170 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 170)) =
        ((leafRunsFast 170).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 170 = leafB_170 := rfl
  have hruns : leafRunsFast 170 = leafRuns_170 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_170 2048 _ _ _ _ _ leafRuns_170 leafB_ok_170 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_171 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 171)) =
        ((leafRunsFast 171).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 171 = leafB_171 := rfl
  have hruns : leafRunsFast 171 = leafRuns_171 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_171 2048 _ _ _ _ _ leafRuns_171 leafB_ok_171 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_172 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 172)) =
        ((leafRunsFast 172).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 172 = leafB_172 := rfl
  have hruns : leafRunsFast 172 = leafRuns_172 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_172 2048 _ _ _ _ _ leafRuns_172 leafB_ok_172 g hmono hX hY Φm Φc Φa Φd

theorem geomGroup0_active (idx : ℕ) (hlo : 0 ≤ idx) (hhi : idx < 173) :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB idx)) =
        ((leafRunsFast idx).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  if hlt : idx < 86 then
    if hlt : idx < 43 then
      if hlt : idx < 21 then
        if hlt : idx < 10 then
          if hlt : idx < 5 then
            if hlt : idx < 2 then
              if hlt : idx < 1 then
                have h : idx = 0 := by omega
                subst h; exact hleaf_0
              else
                have h : idx = 1 := by omega
                subst h; exact hleaf_1
            else
              if hlt : idx < 3 then
                have h : idx = 2 := by omega
                subst h; exact hleaf_2
              else
                if hlt : idx < 4 then
                  have h : idx = 3 := by omega
                  subst h; exact hleaf_3
                else
                  have h : idx = 4 := by omega
                  subst h; exact hleaf_4
          else
            if hlt : idx < 7 then
              if hlt : idx < 6 then
                have h : idx = 5 := by omega
                subst h; exact hleaf_5
              else
                have h : idx = 6 := by omega
                subst h; exact hleaf_6
            else
              if hlt : idx < 8 then
                have h : idx = 7 := by omega
                subst h; exact hleaf_7
              else
                if hlt : idx < 9 then
                  have h : idx = 8 := by omega
                  subst h; exact hleaf_8
                else
                  have h : idx = 9 := by omega
                  subst h; exact hleaf_9
        else
          if hlt : idx < 15 then
            if hlt : idx < 12 then
              if hlt : idx < 11 then
                have h : idx = 10 := by omega
                subst h; exact hleaf_10
              else
                have h : idx = 11 := by omega
                subst h; exact hleaf_11
            else
              if hlt : idx < 13 then
                have h : idx = 12 := by omega
                subst h; exact hleaf_12
              else
                if hlt : idx < 14 then
                  have h : idx = 13 := by omega
                  subst h; exact hleaf_13
                else
                  have h : idx = 14 := by omega
                  subst h; exact hleaf_14
          else
            if hlt : idx < 18 then
              if hlt : idx < 16 then
                have h : idx = 15 := by omega
                subst h; exact hleaf_15
              else
                if hlt : idx < 17 then
                  have h : idx = 16 := by omega
                  subst h; exact hleaf_16
                else
                  have h : idx = 17 := by omega
                  subst h; exact hleaf_17
            else
              if hlt : idx < 19 then
                have h : idx = 18 := by omega
                subst h; exact hleaf_18
              else
                if hlt : idx < 20 then
                  have h : idx = 19 := by omega
                  subst h; exact hleaf_19
                else
                  have h : idx = 20 := by omega
                  subst h; exact hleaf_20
      else
        if hlt : idx < 32 then
          if hlt : idx < 26 then
            if hlt : idx < 23 then
              if hlt : idx < 22 then
                have h : idx = 21 := by omega
                subst h; exact hleaf_21
              else
                have h : idx = 22 := by omega
                subst h; exact hleaf_22
            else
              if hlt : idx < 24 then
                have h : idx = 23 := by omega
                subst h; exact hleaf_23
              else
                if hlt : idx < 25 then
                  have h : idx = 24 := by omega
                  subst h; exact hleaf_24
                else
                  have h : idx = 25 := by omega
                  subst h; exact hleaf_25
          else
            if hlt : idx < 29 then
              if hlt : idx < 27 then
                have h : idx = 26 := by omega
                subst h; exact hleaf_26
              else
                if hlt : idx < 28 then
                  have h : idx = 27 := by omega
                  subst h; exact hleaf_27
                else
                  have h : idx = 28 := by omega
                  subst h; exact hleaf_28
            else
              if hlt : idx < 30 then
                have h : idx = 29 := by omega
                subst h; exact hleaf_29
              else
                if hlt : idx < 31 then
                  have h : idx = 30 := by omega
                  subst h; exact hleaf_30
                else
                  have h : idx = 31 := by omega
                  subst h; exact hleaf_31
        else
          if hlt : idx < 37 then
            if hlt : idx < 34 then
              if hlt : idx < 33 then
                have h : idx = 32 := by omega
                subst h; exact hleaf_32
              else
                have h : idx = 33 := by omega
                subst h; exact hleaf_33
            else
              if hlt : idx < 35 then
                have h : idx = 34 := by omega
                subst h; exact hleaf_34
              else
                if hlt : idx < 36 then
                  have h : idx = 35 := by omega
                  subst h; exact hleaf_35
                else
                  have h : idx = 36 := by omega
                  subst h; exact hleaf_36
          else
            if hlt : idx < 40 then
              if hlt : idx < 38 then
                have h : idx = 37 := by omega
                subst h; exact hleaf_37
              else
                if hlt : idx < 39 then
                  have h : idx = 38 := by omega
                  subst h; exact hleaf_38
                else
                  have h : idx = 39 := by omega
                  subst h; exact hleaf_39
            else
              if hlt : idx < 41 then
                have h : idx = 40 := by omega
                subst h; exact hleaf_40
              else
                if hlt : idx < 42 then
                  have h : idx = 41 := by omega
                  subst h; exact hleaf_41
                else
                  have h : idx = 42 := by omega
                  subst h; exact hleaf_42
    else
      if hlt : idx < 64 then
        if hlt : idx < 53 then
          if hlt : idx < 48 then
            if hlt : idx < 45 then
              if hlt : idx < 44 then
                have h : idx = 43 := by omega
                subst h; exact hleaf_43
              else
                have h : idx = 44 := by omega
                subst h; exact hleaf_44
            else
              if hlt : idx < 46 then
                have h : idx = 45 := by omega
                subst h; exact hleaf_45
              else
                if hlt : idx < 47 then
                  have h : idx = 46 := by omega
                  subst h; exact hleaf_46
                else
                  have h : idx = 47 := by omega
                  subst h; exact hleaf_47
          else
            if hlt : idx < 50 then
              if hlt : idx < 49 then
                have h : idx = 48 := by omega
                subst h; exact hleaf_48
              else
                have h : idx = 49 := by omega
                subst h; exact hleaf_49
            else
              if hlt : idx < 51 then
                have h : idx = 50 := by omega
                subst h; exact hleaf_50
              else
                if hlt : idx < 52 then
                  have h : idx = 51 := by omega
                  subst h; exact hleaf_51
                else
                  have h : idx = 52 := by omega
                  subst h; exact hleaf_52
        else
          if hlt : idx < 58 then
            if hlt : idx < 55 then
              if hlt : idx < 54 then
                have h : idx = 53 := by omega
                subst h; exact hleaf_53
              else
                have h : idx = 54 := by omega
                subst h; exact hleaf_54
            else
              if hlt : idx < 56 then
                have h : idx = 55 := by omega
                subst h; exact hleaf_55
              else
                if hlt : idx < 57 then
                  have h : idx = 56 := by omega
                  subst h; exact hleaf_56
                else
                  have h : idx = 57 := by omega
                  subst h; exact hleaf_57
          else
            if hlt : idx < 61 then
              if hlt : idx < 59 then
                have h : idx = 58 := by omega
                subst h; exact hleaf_58
              else
                if hlt : idx < 60 then
                  have h : idx = 59 := by omega
                  subst h; exact hleaf_59
                else
                  have h : idx = 60 := by omega
                  subst h; exact hleaf_60
            else
              if hlt : idx < 62 then
                have h : idx = 61 := by omega
                subst h; exact hleaf_61
              else
                if hlt : idx < 63 then
                  have h : idx = 62 := by omega
                  subst h; exact hleaf_62
                else
                  have h : idx = 63 := by omega
                  subst h; exact hleaf_63
      else
        if hlt : idx < 75 then
          if hlt : idx < 69 then
            if hlt : idx < 66 then
              if hlt : idx < 65 then
                have h : idx = 64 := by omega
                subst h; exact hleaf_64
              else
                have h : idx = 65 := by omega
                subst h; exact hleaf_65
            else
              if hlt : idx < 67 then
                have h : idx = 66 := by omega
                subst h; exact hleaf_66
              else
                if hlt : idx < 68 then
                  have h : idx = 67 := by omega
                  subst h; exact hleaf_67
                else
                  have h : idx = 68 := by omega
                  subst h; exact hleaf_68
          else
            if hlt : idx < 72 then
              if hlt : idx < 70 then
                have h : idx = 69 := by omega
                subst h; exact hleaf_69
              else
                if hlt : idx < 71 then
                  have h : idx = 70 := by omega
                  subst h; exact hleaf_70
                else
                  have h : idx = 71 := by omega
                  subst h; exact hleaf_71
            else
              if hlt : idx < 73 then
                have h : idx = 72 := by omega
                subst h; exact hleaf_72
              else
                if hlt : idx < 74 then
                  have h : idx = 73 := by omega
                  subst h; exact hleaf_73
                else
                  have h : idx = 74 := by omega
                  subst h; exact hleaf_74
        else
          if hlt : idx < 80 then
            if hlt : idx < 77 then
              if hlt : idx < 76 then
                have h : idx = 75 := by omega
                subst h; exact hleaf_75
              else
                have h : idx = 76 := by omega
                subst h; exact hleaf_76
            else
              if hlt : idx < 78 then
                have h : idx = 77 := by omega
                subst h; exact hleaf_77
              else
                if hlt : idx < 79 then
                  have h : idx = 78 := by omega
                  subst h; exact hleaf_78
                else
                  have h : idx = 79 := by omega
                  subst h; exact hleaf_79
          else
            if hlt : idx < 83 then
              if hlt : idx < 81 then
                have h : idx = 80 := by omega
                subst h; exact hleaf_80
              else
                if hlt : idx < 82 then
                  have h : idx = 81 := by omega
                  subst h; exact hleaf_81
                else
                  have h : idx = 82 := by omega
                  subst h; exact hleaf_82
            else
              if hlt : idx < 84 then
                have h : idx = 83 := by omega
                subst h; exact hleaf_83
              else
                if hlt : idx < 85 then
                  have h : idx = 84 := by omega
                  subst h; exact hleaf_84
                else
                  have h : idx = 85 := by omega
                  subst h; exact hleaf_85
  else
    if hlt : idx < 129 then
      if hlt : idx < 107 then
        if hlt : idx < 96 then
          if hlt : idx < 91 then
            if hlt : idx < 88 then
              if hlt : idx < 87 then
                have h : idx = 86 := by omega
                subst h; exact hleaf_86
              else
                have h : idx = 87 := by omega
                subst h; exact hleaf_87
            else
              if hlt : idx < 89 then
                have h : idx = 88 := by omega
                subst h; exact hleaf_88
              else
                if hlt : idx < 90 then
                  have h : idx = 89 := by omega
                  subst h; exact hleaf_89
                else
                  have h : idx = 90 := by omega
                  subst h; exact hleaf_90
          else
            if hlt : idx < 93 then
              if hlt : idx < 92 then
                have h : idx = 91 := by omega
                subst h; exact hleaf_91
              else
                have h : idx = 92 := by omega
                subst h; exact hleaf_92
            else
              if hlt : idx < 94 then
                have h : idx = 93 := by omega
                subst h; exact hleaf_93
              else
                if hlt : idx < 95 then
                  have h : idx = 94 := by omega
                  subst h; exact hleaf_94
                else
                  have h : idx = 95 := by omega
                  subst h; exact hleaf_95
        else
          if hlt : idx < 101 then
            if hlt : idx < 98 then
              if hlt : idx < 97 then
                have h : idx = 96 := by omega
                subst h; exact hleaf_96
              else
                have h : idx = 97 := by omega
                subst h; exact hleaf_97
            else
              if hlt : idx < 99 then
                have h : idx = 98 := by omega
                subst h; exact hleaf_98
              else
                if hlt : idx < 100 then
                  have h : idx = 99 := by omega
                  subst h; exact hleaf_99
                else
                  have h : idx = 100 := by omega
                  subst h; exact hleaf_100
          else
            if hlt : idx < 104 then
              if hlt : idx < 102 then
                have h : idx = 101 := by omega
                subst h; exact hleaf_101
              else
                if hlt : idx < 103 then
                  have h : idx = 102 := by omega
                  subst h; exact hleaf_102
                else
                  have h : idx = 103 := by omega
                  subst h; exact hleaf_103
            else
              if hlt : idx < 105 then
                have h : idx = 104 := by omega
                subst h; exact hleaf_104
              else
                if hlt : idx < 106 then
                  have h : idx = 105 := by omega
                  subst h; exact hleaf_105
                else
                  have h : idx = 106 := by omega
                  subst h; exact hleaf_106
      else
        if hlt : idx < 118 then
          if hlt : idx < 112 then
            if hlt : idx < 109 then
              if hlt : idx < 108 then
                have h : idx = 107 := by omega
                subst h; exact hleaf_107
              else
                have h : idx = 108 := by omega
                subst h; exact hleaf_108
            else
              if hlt : idx < 110 then
                have h : idx = 109 := by omega
                subst h; exact hleaf_109
              else
                if hlt : idx < 111 then
                  have h : idx = 110 := by omega
                  subst h; exact hleaf_110
                else
                  have h : idx = 111 := by omega
                  subst h; exact hleaf_111
          else
            if hlt : idx < 115 then
              if hlt : idx < 113 then
                have h : idx = 112 := by omega
                subst h; exact hleaf_112
              else
                if hlt : idx < 114 then
                  have h : idx = 113 := by omega
                  subst h; exact hleaf_113
                else
                  have h : idx = 114 := by omega
                  subst h; exact hleaf_114
            else
              if hlt : idx < 116 then
                have h : idx = 115 := by omega
                subst h; exact hleaf_115
              else
                if hlt : idx < 117 then
                  have h : idx = 116 := by omega
                  subst h; exact hleaf_116
                else
                  have h : idx = 117 := by omega
                  subst h; exact hleaf_117
        else
          if hlt : idx < 123 then
            if hlt : idx < 120 then
              if hlt : idx < 119 then
                have h : idx = 118 := by omega
                subst h; exact hleaf_118
              else
                have h : idx = 119 := by omega
                subst h; exact hleaf_119
            else
              if hlt : idx < 121 then
                have h : idx = 120 := by omega
                subst h; exact hleaf_120
              else
                if hlt : idx < 122 then
                  have h : idx = 121 := by omega
                  subst h; exact hleaf_121
                else
                  have h : idx = 122 := by omega
                  subst h; exact hleaf_122
          else
            if hlt : idx < 126 then
              if hlt : idx < 124 then
                have h : idx = 123 := by omega
                subst h; exact hleaf_123
              else
                if hlt : idx < 125 then
                  have h : idx = 124 := by omega
                  subst h; exact hleaf_124
                else
                  have h : idx = 125 := by omega
                  subst h; exact hleaf_125
            else
              if hlt : idx < 127 then
                have h : idx = 126 := by omega
                subst h; exact hleaf_126
              else
                if hlt : idx < 128 then
                  have h : idx = 127 := by omega
                  subst h; exact hleaf_127
                else
                  have h : idx = 128 := by omega
                  subst h; exact hleaf_128
    else
      if hlt : idx < 151 then
        if hlt : idx < 140 then
          if hlt : idx < 134 then
            if hlt : idx < 131 then
              if hlt : idx < 130 then
                have h : idx = 129 := by omega
                subst h; exact hleaf_129
              else
                have h : idx = 130 := by omega
                subst h; exact hleaf_130
            else
              if hlt : idx < 132 then
                have h : idx = 131 := by omega
                subst h; exact hleaf_131
              else
                if hlt : idx < 133 then
                  have h : idx = 132 := by omega
                  subst h; exact hleaf_132
                else
                  have h : idx = 133 := by omega
                  subst h; exact hleaf_133
          else
            if hlt : idx < 137 then
              if hlt : idx < 135 then
                have h : idx = 134 := by omega
                subst h; exact hleaf_134
              else
                if hlt : idx < 136 then
                  have h : idx = 135 := by omega
                  subst h; exact hleaf_135
                else
                  have h : idx = 136 := by omega
                  subst h; exact hleaf_136
            else
              if hlt : idx < 138 then
                have h : idx = 137 := by omega
                subst h; exact hleaf_137
              else
                if hlt : idx < 139 then
                  have h : idx = 138 := by omega
                  subst h; exact hleaf_138
                else
                  have h : idx = 139 := by omega
                  subst h; exact hleaf_139
        else
          if hlt : idx < 145 then
            if hlt : idx < 142 then
              if hlt : idx < 141 then
                have h : idx = 140 := by omega
                subst h; exact hleaf_140
              else
                have h : idx = 141 := by omega
                subst h; exact hleaf_141
            else
              if hlt : idx < 143 then
                have h : idx = 142 := by omega
                subst h; exact hleaf_142
              else
                if hlt : idx < 144 then
                  have h : idx = 143 := by omega
                  subst h; exact hleaf_143
                else
                  have h : idx = 144 := by omega
                  subst h; exact hleaf_144
          else
            if hlt : idx < 148 then
              if hlt : idx < 146 then
                have h : idx = 145 := by omega
                subst h; exact hleaf_145
              else
                if hlt : idx < 147 then
                  have h : idx = 146 := by omega
                  subst h; exact hleaf_146
                else
                  have h : idx = 147 := by omega
                  subst h; exact hleaf_147
            else
              if hlt : idx < 149 then
                have h : idx = 148 := by omega
                subst h; exact hleaf_148
              else
                if hlt : idx < 150 then
                  have h : idx = 149 := by omega
                  subst h; exact hleaf_149
                else
                  have h : idx = 150 := by omega
                  subst h; exact hleaf_150
      else
        if hlt : idx < 162 then
          if hlt : idx < 156 then
            if hlt : idx < 153 then
              if hlt : idx < 152 then
                have h : idx = 151 := by omega
                subst h; exact hleaf_151
              else
                have h : idx = 152 := by omega
                subst h; exact hleaf_152
            else
              if hlt : idx < 154 then
                have h : idx = 153 := by omega
                subst h; exact hleaf_153
              else
                if hlt : idx < 155 then
                  have h : idx = 154 := by omega
                  subst h; exact hleaf_154
                else
                  have h : idx = 155 := by omega
                  subst h; exact hleaf_155
          else
            if hlt : idx < 159 then
              if hlt : idx < 157 then
                have h : idx = 156 := by omega
                subst h; exact hleaf_156
              else
                if hlt : idx < 158 then
                  have h : idx = 157 := by omega
                  subst h; exact hleaf_157
                else
                  have h : idx = 158 := by omega
                  subst h; exact hleaf_158
            else
              if hlt : idx < 160 then
                have h : idx = 159 := by omega
                subst h; exact hleaf_159
              else
                if hlt : idx < 161 then
                  have h : idx = 160 := by omega
                  subst h; exact hleaf_160
                else
                  have h : idx = 161 := by omega
                  subst h; exact hleaf_161
        else
          if hlt : idx < 167 then
            if hlt : idx < 164 then
              if hlt : idx < 163 then
                have h : idx = 162 := by omega
                subst h; exact hleaf_162
              else
                have h : idx = 163 := by omega
                subst h; exact hleaf_163
            else
              if hlt : idx < 165 then
                have h : idx = 164 := by omega
                subst h; exact hleaf_164
              else
                if hlt : idx < 166 then
                  have h : idx = 165 := by omega
                  subst h; exact hleaf_165
                else
                  have h : idx = 166 := by omega
                  subst h; exact hleaf_166
          else
            if hlt : idx < 170 then
              if hlt : idx < 168 then
                have h : idx = 167 := by omega
                subst h; exact hleaf_167
              else
                if hlt : idx < 169 then
                  have h : idx = 168 := by omega
                  subst h; exact hleaf_168
                else
                  have h : idx = 169 := by omega
                  subst h; exact hleaf_169
            else
              if hlt : idx < 171 then
                have h : idx = 170 := by omega
                subst h; exact hleaf_170
              else
                if hlt : idx < 172 then
                  have h : idx = 171 := by omega
                  subst h; exact hleaf_171
                else
                  have h : idx = 172 := by omega
                  subst h; exact hleaf_172

end SquareSite.Upper.Tile4x5
