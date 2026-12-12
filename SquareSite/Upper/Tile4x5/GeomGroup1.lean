import SquareSite.Upper.Tile4x5Witness
import SquareSite.Upper.Tile4x5.OrbCode
import SquareSite.Upper.Tile4x5.TreeB
import SquareSite.Upper.Tile4x5.AllRuns
import SquareSite.Upper.Tile4x5.Chunk4
import SquareSite.Upper.Tile4x5.Chunk5
import SquareSite.Upper.Tile4x5.Chunk6
import SquareSite.Upper.Tile4x5.Chunk7

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace SquareSite.Upper.Tile4x5
open SquareSite SquareSite.Upper.TorusRusso SquareSite.Upper.TileVerifier SquareSite.Upper.TilePartition SquareSite.Upper.TileMaster SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Witness

private theorem hleaf_173 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 173)) =
        ((leafRunsFast 173).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 173 = leafB_173 := rfl
  have hruns : leafRunsFast 173 = leafRuns_173 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_173 2048 _ _ _ _ _ leafRuns_173 leafB_ok_173 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_174 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 174)) =
        ((leafRunsFast 174).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 174 = leafB_174 := rfl
  have hruns : leafRunsFast 174 = leafRuns_174 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_174 2048 _ _ _ _ _ leafRuns_174 leafB_ok_174 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_175 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 175)) =
        ((leafRunsFast 175).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 175 = leafB_175 := rfl
  have hruns : leafRunsFast 175 = leafRuns_175 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_175 2048 _ _ _ _ _ leafRuns_175 leafB_ok_175 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_176 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 176)) =
        ((leafRunsFast 176).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 176 = leafB_176 := rfl
  have hruns : leafRunsFast 176 = leafRuns_176 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_176 2048 _ _ _ _ _ leafRuns_176 leafB_ok_176 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_177 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 177)) =
        ((leafRunsFast 177).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 177 = leafB_177 := rfl
  have hruns : leafRunsFast 177 = leafRuns_177 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_177 2048 _ _ _ _ _ leafRuns_177 leafB_ok_177 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_178 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 178)) =
        ((leafRunsFast 178).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 178 = leafB_178 := rfl
  have hruns : leafRunsFast 178 = leafRuns_178 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_178 2048 _ _ _ _ _ leafRuns_178 leafB_ok_178 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_179 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 179)) =
        ((leafRunsFast 179).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 179 = leafB_179 := rfl
  have hruns : leafRunsFast 179 = leafRuns_179 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_179 2048 _ _ _ _ _ leafRuns_179 leafB_ok_179 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_180 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 180)) =
        ((leafRunsFast 180).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 180 = leafB_180 := rfl
  have hruns : leafRunsFast 180 = leafRuns_180 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_180 2048 _ _ _ _ _ leafRuns_180 leafB_ok_180 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_181 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 181)) =
        ((leafRunsFast 181).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 181 = leafB_181 := rfl
  have hruns : leafRunsFast 181 = leafRuns_181 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_181 2048 _ _ _ _ _ leafRuns_181 leafB_ok_181 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_182 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 182)) =
        ((leafRunsFast 182).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 182 = leafB_182 := rfl
  have hruns : leafRunsFast 182 = leafRuns_182 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_182 2048 _ _ _ _ _ leafRuns_182 leafB_ok_182 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_183 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 183)) =
        ((leafRunsFast 183).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 183 = leafB_183 := rfl
  have hruns : leafRunsFast 183 = leafRuns_183 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_183 2048 _ _ _ _ _ leafRuns_183 leafB_ok_183 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_184 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 184)) =
        ((leafRunsFast 184).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 184 = leafB_184 := rfl
  have hruns : leafRunsFast 184 = leafRuns_184 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_184 2048 _ _ _ _ _ leafRuns_184 leafB_ok_184 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_185 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 185)) =
        ((leafRunsFast 185).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 185 = leafB_185 := rfl
  have hruns : leafRunsFast 185 = leafRuns_185 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_185 2048 _ _ _ _ _ leafRuns_185 leafB_ok_185 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_186 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 186)) =
        ((leafRunsFast 186).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 186 = leafB_186 := rfl
  have hruns : leafRunsFast 186 = leafRuns_186 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_186 2048 _ _ _ _ _ leafRuns_186 leafB_ok_186 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_187 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 187)) =
        ((leafRunsFast 187).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 187 = leafB_187 := rfl
  have hruns : leafRunsFast 187 = leafRuns_187 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_187 2048 _ _ _ _ _ leafRuns_187 leafB_ok_187 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_188 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 188)) =
        ((leafRunsFast 188).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 188 = leafB_188 := rfl
  have hruns : leafRunsFast 188 = leafRuns_188 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_188 2048 _ _ _ _ _ leafRuns_188 leafB_ok_188 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_189 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 189)) =
        ((leafRunsFast 189).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 189 = leafB_189 := rfl
  have hruns : leafRunsFast 189 = leafRuns_189 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_189 2048 _ _ _ _ _ leafRuns_189 leafB_ok_189 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_190 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 190)) =
        ((leafRunsFast 190).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 190 = leafB_190 := rfl
  have hruns : leafRunsFast 190 = leafRuns_190 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_190 2048 _ _ _ _ _ leafRuns_190 leafB_ok_190 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_191 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 191)) =
        ((leafRunsFast 191).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 191 = leafB_191 := rfl
  have hruns : leafRunsFast 191 = leafRuns_191 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_191 2048 _ _ _ _ _ leafRuns_191 leafB_ok_191 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_192 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 192)) =
        ((leafRunsFast 192).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 192 = leafB_192 := rfl
  have hruns : leafRunsFast 192 = leafRuns_192 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_192 2048 _ _ _ _ _ leafRuns_192 leafB_ok_192 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_193 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 193)) =
        ((leafRunsFast 193).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 193 = leafB_193 := rfl
  have hruns : leafRunsFast 193 = leafRuns_193 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_193 2048 _ _ _ _ _ leafRuns_193 leafB_ok_193 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_194 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 194)) =
        ((leafRunsFast 194).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 194 = leafB_194 := rfl
  have hruns : leafRunsFast 194 = leafRuns_194 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_194 2048 _ _ _ _ _ leafRuns_194 leafB_ok_194 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_195 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 195)) =
        ((leafRunsFast 195).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 195 = leafB_195 := rfl
  have hruns : leafRunsFast 195 = leafRuns_195 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_195 2048 _ _ _ _ _ leafRuns_195 leafB_ok_195 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_196 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 196)) =
        ((leafRunsFast 196).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 196 = leafB_196 := rfl
  have hruns : leafRunsFast 196 = leafRuns_196 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_196 2048 _ _ _ _ _ leafRuns_196 leafB_ok_196 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_197 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 197)) =
        ((leafRunsFast 197).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 197 = leafB_197 := rfl
  have hruns : leafRunsFast 197 = leafRuns_197 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_197 2048 _ _ _ _ _ leafRuns_197 leafB_ok_197 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_198 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 198)) =
        ((leafRunsFast 198).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 198 = leafB_198 := rfl
  have hruns : leafRunsFast 198 = leafRuns_198 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_198 2048 _ _ _ _ _ leafRuns_198 leafB_ok_198 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_199 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 199)) =
        ((leafRunsFast 199).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 199 = leafB_199 := rfl
  have hruns : leafRunsFast 199 = leafRuns_199 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_199 2048 _ _ _ _ _ leafRuns_199 leafB_ok_199 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_200 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 200)) =
        ((leafRunsFast 200).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 200 = leafB_200 := rfl
  have hruns : leafRunsFast 200 = leafRuns_200 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_200 2048 _ _ _ _ _ leafRuns_200 leafB_ok_200 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_201 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 201)) =
        ((leafRunsFast 201).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 201 = leafB_201 := rfl
  have hruns : leafRunsFast 201 = leafRuns_201 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_201 2048 _ _ _ _ _ leafRuns_201 leafB_ok_201 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_202 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 202)) =
        ((leafRunsFast 202).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 202 = leafB_202 := rfl
  have hruns : leafRunsFast 202 = leafRuns_202 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_202 2048 _ _ _ _ _ leafRuns_202 leafB_ok_202 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_203 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 203)) =
        ((leafRunsFast 203).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 203 = leafB_203 := rfl
  have hruns : leafRunsFast 203 = leafRuns_203 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_203 2048 _ _ _ _ _ leafRuns_203 leafB_ok_203 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_204 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 204)) =
        ((leafRunsFast 204).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 204 = leafB_204 := rfl
  have hruns : leafRunsFast 204 = leafRuns_204 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_204 2048 _ _ _ _ _ leafRuns_204 leafB_ok_204 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_205 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 205)) =
        ((leafRunsFast 205).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 205 = leafB_205 := rfl
  have hruns : leafRunsFast 205 = leafRuns_205 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_205 2048 _ _ _ _ _ leafRuns_205 leafB_ok_205 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_206 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 206)) =
        ((leafRunsFast 206).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 206 = leafB_206 := rfl
  have hruns : leafRunsFast 206 = leafRuns_206 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_206 2048 _ _ _ _ _ leafRuns_206 leafB_ok_206 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_207 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 207)) =
        ((leafRunsFast 207).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 207 = leafB_207 := rfl
  have hruns : leafRunsFast 207 = leafRuns_207 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_207 2048 _ _ _ _ _ leafRuns_207 leafB_ok_207 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_208 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 208)) =
        ((leafRunsFast 208).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 208 = leafB_208 := rfl
  have hruns : leafRunsFast 208 = leafRuns_208 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_208 2048 _ _ _ _ _ leafRuns_208 leafB_ok_208 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_209 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 209)) =
        ((leafRunsFast 209).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 209 = leafB_209 := rfl
  have hruns : leafRunsFast 209 = leafRuns_209 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_209 2048 _ _ _ _ _ leafRuns_209 leafB_ok_209 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_210 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 210)) =
        ((leafRunsFast 210).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 210 = leafB_210 := rfl
  have hruns : leafRunsFast 210 = leafRuns_210 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_210 2048 _ _ _ _ _ leafRuns_210 leafB_ok_210 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_211 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 211)) =
        ((leafRunsFast 211).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 211 = leafB_211 := rfl
  have hruns : leafRunsFast 211 = leafRuns_211 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_211 2048 _ _ _ _ _ leafRuns_211 leafB_ok_211 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_212 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 212)) =
        ((leafRunsFast 212).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 212 = leafB_212 := rfl
  have hruns : leafRunsFast 212 = leafRuns_212 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_212 2048 _ _ _ _ _ leafRuns_212 leafB_ok_212 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_213 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 213)) =
        ((leafRunsFast 213).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 213 = leafB_213 := rfl
  have hruns : leafRunsFast 213 = leafRuns_213 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_213 2048 _ _ _ _ _ leafRuns_213 leafB_ok_213 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_214 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 214)) =
        ((leafRunsFast 214).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 214 = leafB_214 := rfl
  have hruns : leafRunsFast 214 = leafRuns_214 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_214 2048 _ _ _ _ _ leafRuns_214 leafB_ok_214 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_215 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 215)) =
        ((leafRunsFast 215).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 215 = leafB_215 := rfl
  have hruns : leafRunsFast 215 = leafRuns_215 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_215 2048 _ _ _ _ _ leafRuns_215 leafB_ok_215 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_216 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 216)) =
        ((leafRunsFast 216).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 216 = leafB_216 := rfl
  have hruns : leafRunsFast 216 = leafRuns_216 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_216 2048 _ _ _ _ _ leafRuns_216 leafB_ok_216 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_217 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 217)) =
        ((leafRunsFast 217).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 217 = leafB_217 := rfl
  have hruns : leafRunsFast 217 = leafRuns_217 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_217 2048 _ _ _ _ _ leafRuns_217 leafB_ok_217 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_218 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 218)) =
        ((leafRunsFast 218).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 218 = leafB_218 := rfl
  have hruns : leafRunsFast 218 = leafRuns_218 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_218 2048 _ _ _ _ _ leafRuns_218 leafB_ok_218 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_219 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 219)) =
        ((leafRunsFast 219).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 219 = leafB_219 := rfl
  have hruns : leafRunsFast 219 = leafRuns_219 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_219 2048 _ _ _ _ _ leafRuns_219 leafB_ok_219 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_220 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 220)) =
        ((leafRunsFast 220).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 220 = leafB_220 := rfl
  have hruns : leafRunsFast 220 = leafRuns_220 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_220 2048 _ _ _ _ _ leafRuns_220 leafB_ok_220 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_221 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 221)) =
        ((leafRunsFast 221).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 221 = leafB_221 := rfl
  have hruns : leafRunsFast 221 = leafRuns_221 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_221 2048 _ _ _ _ _ leafRuns_221 leafB_ok_221 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_222 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 222)) =
        ((leafRunsFast 222).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 222 = leafB_222 := rfl
  have hruns : leafRunsFast 222 = leafRuns_222 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_222 2048 _ _ _ _ _ leafRuns_222 leafB_ok_222 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_223 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 223)) =
        ((leafRunsFast 223).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 223 = leafB_223 := rfl
  have hruns : leafRunsFast 223 = leafRuns_223 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_223 2048 _ _ _ _ _ leafRuns_223 leafB_ok_223 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_224 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 224)) =
        ((leafRunsFast 224).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 224 = leafB_224 := rfl
  have hruns : leafRunsFast 224 = leafRuns_224 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_224 2048 _ _ _ _ _ leafRuns_224 leafB_ok_224 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_225 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 225)) =
        ((leafRunsFast 225).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 225 = leafB_225 := rfl
  have hruns : leafRunsFast 225 = leafRuns_225 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_225 2048 _ _ _ _ _ leafRuns_225 leafB_ok_225 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_226 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 226)) =
        ((leafRunsFast 226).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 226 = leafB_226 := rfl
  have hruns : leafRunsFast 226 = leafRuns_226 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_226 2048 _ _ _ _ _ leafRuns_226 leafB_ok_226 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_227 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 227)) =
        ((leafRunsFast 227).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 227 = leafB_227 := rfl
  have hruns : leafRunsFast 227 = leafRuns_227 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_227 2048 _ _ _ _ _ leafRuns_227 leafB_ok_227 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_228 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 228)) =
        ((leafRunsFast 228).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 228 = leafB_228 := rfl
  have hruns : leafRunsFast 228 = leafRuns_228 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_228 2048 _ _ _ _ _ leafRuns_228 leafB_ok_228 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_229 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 229)) =
        ((leafRunsFast 229).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 229 = leafB_229 := rfl
  have hruns : leafRunsFast 229 = leafRuns_229 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_229 2048 _ _ _ _ _ leafRuns_229 leafB_ok_229 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_230 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 230)) =
        ((leafRunsFast 230).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 230 = leafB_230 := rfl
  have hruns : leafRunsFast 230 = leafRuns_230 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_230 2048 _ _ _ _ _ leafRuns_230 leafB_ok_230 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_231 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 231)) =
        ((leafRunsFast 231).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 231 = leafB_231 := rfl
  have hruns : leafRunsFast 231 = leafRuns_231 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_231 2048 _ _ _ _ _ leafRuns_231 leafB_ok_231 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_232 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 232)) =
        ((leafRunsFast 232).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 232 = leafB_232 := rfl
  have hruns : leafRunsFast 232 = leafRuns_232 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_232 2048 _ _ _ _ _ leafRuns_232 leafB_ok_232 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_233 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 233)) =
        ((leafRunsFast 233).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 233 = leafB_233 := rfl
  have hruns : leafRunsFast 233 = leafRuns_233 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_233 2048 _ _ _ _ _ leafRuns_233 leafB_ok_233 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_234 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 234)) =
        ((leafRunsFast 234).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 234 = leafB_234 := rfl
  have hruns : leafRunsFast 234 = leafRuns_234 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_234 2048 _ _ _ _ _ leafRuns_234 leafB_ok_234 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_235 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 235)) =
        ((leafRunsFast 235).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 235 = leafB_235 := rfl
  have hruns : leafRunsFast 235 = leafRuns_235 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_235 2048 _ _ _ _ _ leafRuns_235 leafB_ok_235 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_236 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 236)) =
        ((leafRunsFast 236).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 236 = leafB_236 := rfl
  have hruns : leafRunsFast 236 = leafRuns_236 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_236 2048 _ _ _ _ _ leafRuns_236 leafB_ok_236 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_237 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 237)) =
        ((leafRunsFast 237).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 237 = leafB_237 := rfl
  have hruns : leafRunsFast 237 = leafRuns_237 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_237 2048 _ _ _ _ _ leafRuns_237 leafB_ok_237 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_238 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 238)) =
        ((leafRunsFast 238).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 238 = leafB_238 := rfl
  have hruns : leafRunsFast 238 = leafRuns_238 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_238 2048 _ _ _ _ _ leafRuns_238 leafB_ok_238 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_239 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 239)) =
        ((leafRunsFast 239).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 239 = leafB_239 := rfl
  have hruns : leafRunsFast 239 = leafRuns_239 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_239 2048 _ _ _ _ _ leafRuns_239 leafB_ok_239 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_240 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 240)) =
        ((leafRunsFast 240).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 240 = leafB_240 := rfl
  have hruns : leafRunsFast 240 = leafRuns_240 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_240 2048 _ _ _ _ _ leafRuns_240 leafB_ok_240 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_241 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 241)) =
        ((leafRunsFast 241).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 241 = leafB_241 := rfl
  have hruns : leafRunsFast 241 = leafRuns_241 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_241 2048 _ _ _ _ _ leafRuns_241 leafB_ok_241 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_242 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 242)) =
        ((leafRunsFast 242).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 242 = leafB_242 := rfl
  have hruns : leafRunsFast 242 = leafRuns_242 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_242 2048 _ _ _ _ _ leafRuns_242 leafB_ok_242 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_243 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 243)) =
        ((leafRunsFast 243).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 243 = leafB_243 := rfl
  have hruns : leafRunsFast 243 = leafRuns_243 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_243 2048 _ _ _ _ _ leafRuns_243 leafB_ok_243 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_244 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 244)) =
        ((leafRunsFast 244).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 244 = leafB_244 := rfl
  have hruns : leafRunsFast 244 = leafRuns_244 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_244 2048 _ _ _ _ _ leafRuns_244 leafB_ok_244 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_245 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 245)) =
        ((leafRunsFast 245).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 245 = leafB_245 := rfl
  have hruns : leafRunsFast 245 = leafRuns_245 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_245 2048 _ _ _ _ _ leafRuns_245 leafB_ok_245 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_246 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 246)) =
        ((leafRunsFast 246).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 246 = leafB_246 := rfl
  have hruns : leafRunsFast 246 = leafRuns_246 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_246 2048 _ _ _ _ _ leafRuns_246 leafB_ok_246 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_247 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 247)) =
        ((leafRunsFast 247).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 247 = leafB_247 := rfl
  have hruns : leafRunsFast 247 = leafRuns_247 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_247 2048 _ _ _ _ _ leafRuns_247 leafB_ok_247 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_248 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 248)) =
        ((leafRunsFast 248).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 248 = leafB_248 := rfl
  have hruns : leafRunsFast 248 = leafRuns_248 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_248 2048 _ _ _ _ _ leafRuns_248 leafB_ok_248 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_249 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 249)) =
        ((leafRunsFast 249).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 249 = leafB_249 := rfl
  have hruns : leafRunsFast 249 = leafRuns_249 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_249 2048 _ _ _ _ _ leafRuns_249 leafB_ok_249 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_250 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 250)) =
        ((leafRunsFast 250).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 250 = leafB_250 := rfl
  have hruns : leafRunsFast 250 = leafRuns_250 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_250 2048 _ _ _ _ _ leafRuns_250 leafB_ok_250 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_251 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 251)) =
        ((leafRunsFast 251).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 251 = leafB_251 := rfl
  have hruns : leafRunsFast 251 = leafRuns_251 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_251 2048 _ _ _ _ _ leafRuns_251 leafB_ok_251 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_252 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 252)) =
        ((leafRunsFast 252).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 252 = leafB_252 := rfl
  have hruns : leafRunsFast 252 = leafRuns_252 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_252 2048 _ _ _ _ _ leafRuns_252 leafB_ok_252 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_253 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 253)) =
        ((leafRunsFast 253).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 253 = leafB_253 := rfl
  have hruns : leafRunsFast 253 = leafRuns_253 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_253 2048 _ _ _ _ _ leafRuns_253 leafB_ok_253 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_254 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 254)) =
        ((leafRunsFast 254).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 254 = leafB_254 := rfl
  have hruns : leafRunsFast 254 = leafRuns_254 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_254 2048 _ _ _ _ _ leafRuns_254 leafB_ok_254 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_255 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 255)) =
        ((leafRunsFast 255).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 255 = leafB_255 := rfl
  have hruns : leafRunsFast 255 = leafRuns_255 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_255 2048 _ _ _ _ _ leafRuns_255 leafB_ok_255 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_256 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 256)) =
        ((leafRunsFast 256).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 256 = leafB_256 := rfl
  have hruns : leafRunsFast 256 = leafRuns_256 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_256 2048 _ _ _ _ _ leafRuns_256 leafB_ok_256 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_257 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 257)) =
        ((leafRunsFast 257).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 257 = leafB_257 := rfl
  have hruns : leafRunsFast 257 = leafRuns_257 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_257 2048 _ _ _ _ _ leafRuns_257 leafB_ok_257 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_258 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 258)) =
        ((leafRunsFast 258).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 258 = leafB_258 := rfl
  have hruns : leafRunsFast 258 = leafRuns_258 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_258 2048 _ _ _ _ _ leafRuns_258 leafB_ok_258 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_259 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 259)) =
        ((leafRunsFast 259).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 259 = leafB_259 := rfl
  have hruns : leafRunsFast 259 = leafRuns_259 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_259 2048 _ _ _ _ _ leafRuns_259 leafB_ok_259 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_260 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 260)) =
        ((leafRunsFast 260).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 260 = leafB_260 := rfl
  have hruns : leafRunsFast 260 = leafRuns_260 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_260 2048 _ _ _ _ _ leafRuns_260 leafB_ok_260 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_261 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 261)) =
        ((leafRunsFast 261).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 261 = leafB_261 := rfl
  have hruns : leafRunsFast 261 = leafRuns_261 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_261 2048 _ _ _ _ _ leafRuns_261 leafB_ok_261 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_262 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 262)) =
        ((leafRunsFast 262).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 262 = leafB_262 := rfl
  have hruns : leafRunsFast 262 = leafRuns_262 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_262 2048 _ _ _ _ _ leafRuns_262 leafB_ok_262 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_263 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 263)) =
        ((leafRunsFast 263).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 263 = leafB_263 := rfl
  have hruns : leafRunsFast 263 = leafRuns_263 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_263 2048 _ _ _ _ _ leafRuns_263 leafB_ok_263 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_264 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 264)) =
        ((leafRunsFast 264).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 264 = leafB_264 := rfl
  have hruns : leafRunsFast 264 = leafRuns_264 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_264 2048 _ _ _ _ _ leafRuns_264 leafB_ok_264 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_265 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 265)) =
        ((leafRunsFast 265).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 265 = leafB_265 := rfl
  have hruns : leafRunsFast 265 = leafRuns_265 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_265 2048 _ _ _ _ _ leafRuns_265 leafB_ok_265 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_266 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 266)) =
        ((leafRunsFast 266).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 266 = leafB_266 := rfl
  have hruns : leafRunsFast 266 = leafRuns_266 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_266 2048 _ _ _ _ _ leafRuns_266 leafB_ok_266 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_267 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 267)) =
        ((leafRunsFast 267).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 267 = leafB_267 := rfl
  have hruns : leafRunsFast 267 = leafRuns_267 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_267 2048 _ _ _ _ _ leafRuns_267 leafB_ok_267 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_268 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 268)) =
        ((leafRunsFast 268).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 268 = leafB_268 := rfl
  have hruns : leafRunsFast 268 = leafRuns_268 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_268 2048 _ _ _ _ _ leafRuns_268 leafB_ok_268 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_269 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 269)) =
        ((leafRunsFast 269).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 269 = leafB_269 := rfl
  have hruns : leafRunsFast 269 = leafRuns_269 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_269 2048 _ _ _ _ _ leafRuns_269 leafB_ok_269 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_270 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 270)) =
        ((leafRunsFast 270).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 270 = leafB_270 := rfl
  have hruns : leafRunsFast 270 = leafRuns_270 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_270 2048 _ _ _ _ _ leafRuns_270 leafB_ok_270 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_271 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 271)) =
        ((leafRunsFast 271).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 271 = leafB_271 := rfl
  have hruns : leafRunsFast 271 = leafRuns_271 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_271 2048 _ _ _ _ _ leafRuns_271 leafB_ok_271 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_272 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 272)) =
        ((leafRunsFast 272).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 272 = leafB_272 := rfl
  have hruns : leafRunsFast 272 = leafRuns_272 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_272 2048 _ _ _ _ _ leafRuns_272 leafB_ok_272 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_273 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 273)) =
        ((leafRunsFast 273).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 273 = leafB_273 := rfl
  have hruns : leafRunsFast 273 = leafRuns_273 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_273 2048 _ _ _ _ _ leafRuns_273 leafB_ok_273 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_274 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 274)) =
        ((leafRunsFast 274).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 274 = leafB_274 := rfl
  have hruns : leafRunsFast 274 = leafRuns_274 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_274 2048 _ _ _ _ _ leafRuns_274 leafB_ok_274 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_275 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 275)) =
        ((leafRunsFast 275).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 275 = leafB_275 := rfl
  have hruns : leafRunsFast 275 = leafRuns_275 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_275 2048 _ _ _ _ _ leafRuns_275 leafB_ok_275 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_276 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 276)) =
        ((leafRunsFast 276).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 276 = leafB_276 := rfl
  have hruns : leafRunsFast 276 = leafRuns_276 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_276 2048 _ _ _ _ _ leafRuns_276 leafB_ok_276 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_277 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 277)) =
        ((leafRunsFast 277).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 277 = leafB_277 := rfl
  have hruns : leafRunsFast 277 = leafRuns_277 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_277 2048 _ _ _ _ _ leafRuns_277 leafB_ok_277 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_278 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 278)) =
        ((leafRunsFast 278).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 278 = leafB_278 := rfl
  have hruns : leafRunsFast 278 = leafRuns_278 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_278 2048 _ _ _ _ _ leafRuns_278 leafB_ok_278 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_279 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 279)) =
        ((leafRunsFast 279).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 279 = leafB_279 := rfl
  have hruns : leafRunsFast 279 = leafRuns_279 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_279 2048 _ _ _ _ _ leafRuns_279 leafB_ok_279 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_280 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 280)) =
        ((leafRunsFast 280).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 280 = leafB_280 := rfl
  have hruns : leafRunsFast 280 = leafRuns_280 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_280 2048 _ _ _ _ _ leafRuns_280 leafB_ok_280 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_281 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 281)) =
        ((leafRunsFast 281).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 281 = leafB_281 := rfl
  have hruns : leafRunsFast 281 = leafRuns_281 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_281 2048 _ _ _ _ _ leafRuns_281 leafB_ok_281 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_282 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 282)) =
        ((leafRunsFast 282).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 282 = leafB_282 := rfl
  have hruns : leafRunsFast 282 = leafRuns_282 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_282 2048 _ _ _ _ _ leafRuns_282 leafB_ok_282 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_283 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 283)) =
        ((leafRunsFast 283).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 283 = leafB_283 := rfl
  have hruns : leafRunsFast 283 = leafRuns_283 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_283 2048 _ _ _ _ _ leafRuns_283 leafB_ok_283 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_284 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 284)) =
        ((leafRunsFast 284).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 284 = leafB_284 := rfl
  have hruns : leafRunsFast 284 = leafRuns_284 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_284 2048 _ _ _ _ _ leafRuns_284 leafB_ok_284 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_285 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 285)) =
        ((leafRunsFast 285).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 285 = leafB_285 := rfl
  have hruns : leafRunsFast 285 = leafRuns_285 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_285 2048 _ _ _ _ _ leafRuns_285 leafB_ok_285 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_286 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 286)) =
        ((leafRunsFast 286).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 286 = leafB_286 := rfl
  have hruns : leafRunsFast 286 = leafRuns_286 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_286 2048 _ _ _ _ _ leafRuns_286 leafB_ok_286 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_287 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 287)) =
        ((leafRunsFast 287).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 287 = leafB_287 := rfl
  have hruns : leafRunsFast 287 = leafRuns_287 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_287 2048 _ _ _ _ _ leafRuns_287 leafB_ok_287 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_288 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 288)) =
        ((leafRunsFast 288).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 288 = leafB_288 := rfl
  have hruns : leafRunsFast 288 = leafRuns_288 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_288 2048 _ _ _ _ _ leafRuns_288 leafB_ok_288 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_289 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 289)) =
        ((leafRunsFast 289).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 289 = leafB_289 := rfl
  have hruns : leafRunsFast 289 = leafRuns_289 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_289 2048 _ _ _ _ _ leafRuns_289 leafB_ok_289 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_290 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 290)) =
        ((leafRunsFast 290).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 290 = leafB_290 := rfl
  have hruns : leafRunsFast 290 = leafRuns_290 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_290 2048 _ _ _ _ _ leafRuns_290 leafB_ok_290 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_291 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 291)) =
        ((leafRunsFast 291).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 291 = leafB_291 := rfl
  have hruns : leafRunsFast 291 = leafRuns_291 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_291 2048 _ _ _ _ _ leafRuns_291 leafB_ok_291 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_292 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 292)) =
        ((leafRunsFast 292).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 292 = leafB_292 := rfl
  have hruns : leafRunsFast 292 = leafRuns_292 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_292 2048 _ _ _ _ _ leafRuns_292 leafB_ok_292 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_293 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 293)) =
        ((leafRunsFast 293).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 293 = leafB_293 := rfl
  have hruns : leafRunsFast 293 = leafRuns_293 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_293 2048 _ _ _ _ _ leafRuns_293 leafB_ok_293 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_294 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 294)) =
        ((leafRunsFast 294).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 294 = leafB_294 := rfl
  have hruns : leafRunsFast 294 = leafRuns_294 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_294 2048 _ _ _ _ _ leafRuns_294 leafB_ok_294 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_295 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 295)) =
        ((leafRunsFast 295).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 295 = leafB_295 := rfl
  have hruns : leafRunsFast 295 = leafRuns_295 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_295 2048 _ _ _ _ _ leafRuns_295 leafB_ok_295 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_296 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 296)) =
        ((leafRunsFast 296).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 296 = leafB_296 := rfl
  have hruns : leafRunsFast 296 = leafRuns_296 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_296 2048 _ _ _ _ _ leafRuns_296 leafB_ok_296 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_297 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 297)) =
        ((leafRunsFast 297).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 297 = leafB_297 := rfl
  have hruns : leafRunsFast 297 = leafRuns_297 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_297 2048 _ _ _ _ _ leafRuns_297 leafB_ok_297 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_298 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 298)) =
        ((leafRunsFast 298).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 298 = leafB_298 := rfl
  have hruns : leafRunsFast 298 = leafRuns_298 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_298 2048 _ _ _ _ _ leafRuns_298 leafB_ok_298 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_299 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 299)) =
        ((leafRunsFast 299).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 299 = leafB_299 := rfl
  have hruns : leafRunsFast 299 = leafRuns_299 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_299 2048 _ _ _ _ _ leafRuns_299 leafB_ok_299 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_300 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 300)) =
        ((leafRunsFast 300).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 300 = leafB_300 := rfl
  have hruns : leafRunsFast 300 = leafRuns_300 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_300 2048 _ _ _ _ _ leafRuns_300 leafB_ok_300 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_301 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 301)) =
        ((leafRunsFast 301).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 301 = leafB_301 := rfl
  have hruns : leafRunsFast 301 = leafRuns_301 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_301 2048 _ _ _ _ _ leafRuns_301 leafB_ok_301 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_302 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 302)) =
        ((leafRunsFast 302).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 302 = leafB_302 := rfl
  have hruns : leafRunsFast 302 = leafRuns_302 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_302 2048 _ _ _ _ _ leafRuns_302 leafB_ok_302 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_303 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 303)) =
        ((leafRunsFast 303).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 303 = leafB_303 := rfl
  have hruns : leafRunsFast 303 = leafRuns_303 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_303 2048 _ _ _ _ _ leafRuns_303 leafB_ok_303 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_304 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 304)) =
        ((leafRunsFast 304).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 304 = leafB_304 := rfl
  have hruns : leafRunsFast 304 = leafRuns_304 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_304 2048 _ _ _ _ _ leafRuns_304 leafB_ok_304 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_305 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 305)) =
        ((leafRunsFast 305).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 305 = leafB_305 := rfl
  have hruns : leafRunsFast 305 = leafRuns_305 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_305 2048 _ _ _ _ _ leafRuns_305 leafB_ok_305 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_306 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 306)) =
        ((leafRunsFast 306).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 306 = leafB_306 := rfl
  have hruns : leafRunsFast 306 = leafRuns_306 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_306 2048 _ _ _ _ _ leafRuns_306 leafB_ok_306 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_307 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 307)) =
        ((leafRunsFast 307).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 307 = leafB_307 := rfl
  have hruns : leafRunsFast 307 = leafRuns_307 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_307 2048 _ _ _ _ _ leafRuns_307 leafB_ok_307 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_308 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 308)) =
        ((leafRunsFast 308).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 308 = leafB_308 := rfl
  have hruns : leafRunsFast 308 = leafRuns_308 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_308 2048 _ _ _ _ _ leafRuns_308 leafB_ok_308 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_309 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 309)) =
        ((leafRunsFast 309).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 309 = leafB_309 := rfl
  have hruns : leafRunsFast 309 = leafRuns_309 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_309 2048 _ _ _ _ _ leafRuns_309 leafB_ok_309 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_310 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 310)) =
        ((leafRunsFast 310).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 310 = leafB_310 := rfl
  have hruns : leafRunsFast 310 = leafRuns_310 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_310 2048 _ _ _ _ _ leafRuns_310 leafB_ok_310 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_311 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 311)) =
        ((leafRunsFast 311).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 311 = leafB_311 := rfl
  have hruns : leafRunsFast 311 = leafRuns_311 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_311 2048 _ _ _ _ _ leafRuns_311 leafB_ok_311 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_312 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 312)) =
        ((leafRunsFast 312).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 312 = leafB_312 := rfl
  have hruns : leafRunsFast 312 = leafRuns_312 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_312 2048 _ _ _ _ _ leafRuns_312 leafB_ok_312 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_313 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 313)) =
        ((leafRunsFast 313).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 313 = leafB_313 := rfl
  have hruns : leafRunsFast 313 = leafRuns_313 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_313 2048 _ _ _ _ _ leafRuns_313 leafB_ok_313 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_314 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 314)) =
        ((leafRunsFast 314).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 314 = leafB_314 := rfl
  have hruns : leafRunsFast 314 = leafRuns_314 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_314 2048 _ _ _ _ _ leafRuns_314 leafB_ok_314 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_315 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 315)) =
        ((leafRunsFast 315).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 315 = leafB_315 := rfl
  have hruns : leafRunsFast 315 = leafRuns_315 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_315 2048 _ _ _ _ _ leafRuns_315 leafB_ok_315 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_316 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 316)) =
        ((leafRunsFast 316).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 316 = leafB_316 := rfl
  have hruns : leafRunsFast 316 = leafRuns_316 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_316 2048 _ _ _ _ _ leafRuns_316 leafB_ok_316 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_317 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 317)) =
        ((leafRunsFast 317).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 317 = leafB_317 := rfl
  have hruns : leafRunsFast 317 = leafRuns_317 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_317 2048 _ _ _ _ _ leafRuns_317 leafB_ok_317 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_318 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 318)) =
        ((leafRunsFast 318).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 318 = leafB_318 := rfl
  have hruns : leafRunsFast 318 = leafRuns_318 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_318 2048 _ _ _ _ _ leafRuns_318 leafB_ok_318 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_319 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 319)) =
        ((leafRunsFast 319).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 319 = leafB_319 := rfl
  have hruns : leafRunsFast 319 = leafRuns_319 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_319 2048 _ _ _ _ _ leafRuns_319 leafB_ok_319 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_320 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 320)) =
        ((leafRunsFast 320).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 320 = leafB_320 := rfl
  have hruns : leafRunsFast 320 = leafRuns_320 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_320 2048 _ _ _ _ _ leafRuns_320 leafB_ok_320 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_321 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 321)) =
        ((leafRunsFast 321).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 321 = leafB_321 := rfl
  have hruns : leafRunsFast 321 = leafRuns_321 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_321 2048 _ _ _ _ _ leafRuns_321 leafB_ok_321 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_322 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 322)) =
        ((leafRunsFast 322).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 322 = leafB_322 := rfl
  have hruns : leafRunsFast 322 = leafRuns_322 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_322 2048 _ _ _ _ _ leafRuns_322 leafB_ok_322 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_323 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 323)) =
        ((leafRunsFast 323).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 323 = leafB_323 := rfl
  have hruns : leafRunsFast 323 = leafRuns_323 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_323 2048 _ _ _ _ _ leafRuns_323 leafB_ok_323 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_324 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 324)) =
        ((leafRunsFast 324).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 324 = leafB_324 := rfl
  have hruns : leafRunsFast 324 = leafRuns_324 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_324 2048 _ _ _ _ _ leafRuns_324 leafB_ok_324 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_325 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 325)) =
        ((leafRunsFast 325).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 325 = leafB_325 := rfl
  have hruns : leafRunsFast 325 = leafRuns_325 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_325 2048 _ _ _ _ _ leafRuns_325 leafB_ok_325 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_326 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 326)) =
        ((leafRunsFast 326).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 326 = leafB_326 := rfl
  have hruns : leafRunsFast 326 = leafRuns_326 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_326 2048 _ _ _ _ _ leafRuns_326 leafB_ok_326 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_327 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 327)) =
        ((leafRunsFast 327).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 327 = leafB_327 := rfl
  have hruns : leafRunsFast 327 = leafRuns_327 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_327 2048 _ _ _ _ _ leafRuns_327 leafB_ok_327 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_328 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 328)) =
        ((leafRunsFast 328).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 328 = leafB_328 := rfl
  have hruns : leafRunsFast 328 = leafRuns_328 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_328 2048 _ _ _ _ _ leafRuns_328 leafB_ok_328 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_329 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 329)) =
        ((leafRunsFast 329).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 329 = leafB_329 := rfl
  have hruns : leafRunsFast 329 = leafRuns_329 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_329 2048 _ _ _ _ _ leafRuns_329 leafB_ok_329 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_330 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 330)) =
        ((leafRunsFast 330).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 330 = leafB_330 := rfl
  have hruns : leafRunsFast 330 = leafRuns_330 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_330 2048 _ _ _ _ _ leafRuns_330 leafB_ok_330 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_331 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 331)) =
        ((leafRunsFast 331).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 331 = leafB_331 := rfl
  have hruns : leafRunsFast 331 = leafRuns_331 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_331 2048 _ _ _ _ _ leafRuns_331 leafB_ok_331 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_332 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 332)) =
        ((leafRunsFast 332).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 332 = leafB_332 := rfl
  have hruns : leafRunsFast 332 = leafRuns_332 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_332 2048 _ _ _ _ _ leafRuns_332 leafB_ok_332 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_333 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 333)) =
        ((leafRunsFast 333).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 333 = leafB_333 := rfl
  have hruns : leafRunsFast 333 = leafRuns_333 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_333 2048 _ _ _ _ _ leafRuns_333 leafB_ok_333 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_334 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 334)) =
        ((leafRunsFast 334).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 334 = leafB_334 := rfl
  have hruns : leafRunsFast 334 = leafRuns_334 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_334 2048 _ _ _ _ _ leafRuns_334 leafB_ok_334 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_335 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 335)) =
        ((leafRunsFast 335).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 335 = leafB_335 := rfl
  have hruns : leafRunsFast 335 = leafRuns_335 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_335 2048 _ _ _ _ _ leafRuns_335 leafB_ok_335 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_336 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 336)) =
        ((leafRunsFast 336).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 336 = leafB_336 := rfl
  have hruns : leafRunsFast 336 = leafRuns_336 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_336 2048 _ _ _ _ _ leafRuns_336 leafB_ok_336 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_337 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 337)) =
        ((leafRunsFast 337).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 337 = leafB_337 := rfl
  have hruns : leafRunsFast 337 = leafRuns_337 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_337 2048 _ _ _ _ _ leafRuns_337 leafB_ok_337 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_338 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 338)) =
        ((leafRunsFast 338).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 338 = leafB_338 := rfl
  have hruns : leafRunsFast 338 = leafRuns_338 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_338 2048 _ _ _ _ _ leafRuns_338 leafB_ok_338 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_339 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 339)) =
        ((leafRunsFast 339).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 339 = leafB_339 := rfl
  have hruns : leafRunsFast 339 = leafRuns_339 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_339 2048 _ _ _ _ _ leafRuns_339 leafB_ok_339 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_340 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 340)) =
        ((leafRunsFast 340).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 340 = leafB_340 := rfl
  have hruns : leafRunsFast 340 = leafRuns_340 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_340 2048 _ _ _ _ _ leafRuns_340 leafB_ok_340 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_341 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 341)) =
        ((leafRunsFast 341).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 341 = leafB_341 := rfl
  have hruns : leafRunsFast 341 = leafRuns_341 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_341 2048 _ _ _ _ _ leafRuns_341 leafB_ok_341 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_342 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 342)) =
        ((leafRunsFast 342).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 342 = leafB_342 := rfl
  have hruns : leafRunsFast 342 = leafRuns_342 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_342 2048 _ _ _ _ _ leafRuns_342 leafB_ok_342 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_343 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 343)) =
        ((leafRunsFast 343).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 343 = leafB_343 := rfl
  have hruns : leafRunsFast 343 = leafRuns_343 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_343 2048 _ _ _ _ _ leafRuns_343 leafB_ok_343 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_344 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 344)) =
        ((leafRunsFast 344).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 344 = leafB_344 := rfl
  have hruns : leafRunsFast 344 = leafRuns_344 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_344 2048 _ _ _ _ _ leafRuns_344 leafB_ok_344 g hmono hX hY Φm Φc Φa Φd

private theorem hleaf_345 :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB 345)) =
        ((leafRunsFast 345).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  intro g Φm Φc Φa Φd hmono hX hY
  have hget : BTree.get 10 tB 345 = leafB_345 := rfl
  have hruns : leafRunsFast 345 = leafRuns_345 := rfl
  rw [hget, hruns]
  exact sumLeafB_eq_sumRuns4x5 orbCodeTree leafB_345 2048 _ _ _ _ _ leafRuns_345 leafB_ok_345 g hmono hX hY Φm Φc Φa Φd

theorem geomGroup1_active (idx : ℕ) (hlo : 173 ≤ idx) (hhi : idx < 346) :
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB idx)) =
        ((leafRunsFast idx).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  if hlt : idx < 259 then
    if hlt : idx < 216 then
      if hlt : idx < 194 then
        if hlt : idx < 183 then
          if hlt : idx < 178 then
            if hlt : idx < 175 then
              if hlt : idx < 174 then
                have h : idx = 173 := by omega
                subst h; exact hleaf_173
              else
                have h : idx = 174 := by omega
                subst h; exact hleaf_174
            else
              if hlt : idx < 176 then
                have h : idx = 175 := by omega
                subst h; exact hleaf_175
              else
                if hlt : idx < 177 then
                  have h : idx = 176 := by omega
                  subst h; exact hleaf_176
                else
                  have h : idx = 177 := by omega
                  subst h; exact hleaf_177
          else
            if hlt : idx < 180 then
              if hlt : idx < 179 then
                have h : idx = 178 := by omega
                subst h; exact hleaf_178
              else
                have h : idx = 179 := by omega
                subst h; exact hleaf_179
            else
              if hlt : idx < 181 then
                have h : idx = 180 := by omega
                subst h; exact hleaf_180
              else
                if hlt : idx < 182 then
                  have h : idx = 181 := by omega
                  subst h; exact hleaf_181
                else
                  have h : idx = 182 := by omega
                  subst h; exact hleaf_182
        else
          if hlt : idx < 188 then
            if hlt : idx < 185 then
              if hlt : idx < 184 then
                have h : idx = 183 := by omega
                subst h; exact hleaf_183
              else
                have h : idx = 184 := by omega
                subst h; exact hleaf_184
            else
              if hlt : idx < 186 then
                have h : idx = 185 := by omega
                subst h; exact hleaf_185
              else
                if hlt : idx < 187 then
                  have h : idx = 186 := by omega
                  subst h; exact hleaf_186
                else
                  have h : idx = 187 := by omega
                  subst h; exact hleaf_187
          else
            if hlt : idx < 191 then
              if hlt : idx < 189 then
                have h : idx = 188 := by omega
                subst h; exact hleaf_188
              else
                if hlt : idx < 190 then
                  have h : idx = 189 := by omega
                  subst h; exact hleaf_189
                else
                  have h : idx = 190 := by omega
                  subst h; exact hleaf_190
            else
              if hlt : idx < 192 then
                have h : idx = 191 := by omega
                subst h; exact hleaf_191
              else
                if hlt : idx < 193 then
                  have h : idx = 192 := by omega
                  subst h; exact hleaf_192
                else
                  have h : idx = 193 := by omega
                  subst h; exact hleaf_193
      else
        if hlt : idx < 205 then
          if hlt : idx < 199 then
            if hlt : idx < 196 then
              if hlt : idx < 195 then
                have h : idx = 194 := by omega
                subst h; exact hleaf_194
              else
                have h : idx = 195 := by omega
                subst h; exact hleaf_195
            else
              if hlt : idx < 197 then
                have h : idx = 196 := by omega
                subst h; exact hleaf_196
              else
                if hlt : idx < 198 then
                  have h : idx = 197 := by omega
                  subst h; exact hleaf_197
                else
                  have h : idx = 198 := by omega
                  subst h; exact hleaf_198
          else
            if hlt : idx < 202 then
              if hlt : idx < 200 then
                have h : idx = 199 := by omega
                subst h; exact hleaf_199
              else
                if hlt : idx < 201 then
                  have h : idx = 200 := by omega
                  subst h; exact hleaf_200
                else
                  have h : idx = 201 := by omega
                  subst h; exact hleaf_201
            else
              if hlt : idx < 203 then
                have h : idx = 202 := by omega
                subst h; exact hleaf_202
              else
                if hlt : idx < 204 then
                  have h : idx = 203 := by omega
                  subst h; exact hleaf_203
                else
                  have h : idx = 204 := by omega
                  subst h; exact hleaf_204
        else
          if hlt : idx < 210 then
            if hlt : idx < 207 then
              if hlt : idx < 206 then
                have h : idx = 205 := by omega
                subst h; exact hleaf_205
              else
                have h : idx = 206 := by omega
                subst h; exact hleaf_206
            else
              if hlt : idx < 208 then
                have h : idx = 207 := by omega
                subst h; exact hleaf_207
              else
                if hlt : idx < 209 then
                  have h : idx = 208 := by omega
                  subst h; exact hleaf_208
                else
                  have h : idx = 209 := by omega
                  subst h; exact hleaf_209
          else
            if hlt : idx < 213 then
              if hlt : idx < 211 then
                have h : idx = 210 := by omega
                subst h; exact hleaf_210
              else
                if hlt : idx < 212 then
                  have h : idx = 211 := by omega
                  subst h; exact hleaf_211
                else
                  have h : idx = 212 := by omega
                  subst h; exact hleaf_212
            else
              if hlt : idx < 214 then
                have h : idx = 213 := by omega
                subst h; exact hleaf_213
              else
                if hlt : idx < 215 then
                  have h : idx = 214 := by omega
                  subst h; exact hleaf_214
                else
                  have h : idx = 215 := by omega
                  subst h; exact hleaf_215
    else
      if hlt : idx < 237 then
        if hlt : idx < 226 then
          if hlt : idx < 221 then
            if hlt : idx < 218 then
              if hlt : idx < 217 then
                have h : idx = 216 := by omega
                subst h; exact hleaf_216
              else
                have h : idx = 217 := by omega
                subst h; exact hleaf_217
            else
              if hlt : idx < 219 then
                have h : idx = 218 := by omega
                subst h; exact hleaf_218
              else
                if hlt : idx < 220 then
                  have h : idx = 219 := by omega
                  subst h; exact hleaf_219
                else
                  have h : idx = 220 := by omega
                  subst h; exact hleaf_220
          else
            if hlt : idx < 223 then
              if hlt : idx < 222 then
                have h : idx = 221 := by omega
                subst h; exact hleaf_221
              else
                have h : idx = 222 := by omega
                subst h; exact hleaf_222
            else
              if hlt : idx < 224 then
                have h : idx = 223 := by omega
                subst h; exact hleaf_223
              else
                if hlt : idx < 225 then
                  have h : idx = 224 := by omega
                  subst h; exact hleaf_224
                else
                  have h : idx = 225 := by omega
                  subst h; exact hleaf_225
        else
          if hlt : idx < 231 then
            if hlt : idx < 228 then
              if hlt : idx < 227 then
                have h : idx = 226 := by omega
                subst h; exact hleaf_226
              else
                have h : idx = 227 := by omega
                subst h; exact hleaf_227
            else
              if hlt : idx < 229 then
                have h : idx = 228 := by omega
                subst h; exact hleaf_228
              else
                if hlt : idx < 230 then
                  have h : idx = 229 := by omega
                  subst h; exact hleaf_229
                else
                  have h : idx = 230 := by omega
                  subst h; exact hleaf_230
          else
            if hlt : idx < 234 then
              if hlt : idx < 232 then
                have h : idx = 231 := by omega
                subst h; exact hleaf_231
              else
                if hlt : idx < 233 then
                  have h : idx = 232 := by omega
                  subst h; exact hleaf_232
                else
                  have h : idx = 233 := by omega
                  subst h; exact hleaf_233
            else
              if hlt : idx < 235 then
                have h : idx = 234 := by omega
                subst h; exact hleaf_234
              else
                if hlt : idx < 236 then
                  have h : idx = 235 := by omega
                  subst h; exact hleaf_235
                else
                  have h : idx = 236 := by omega
                  subst h; exact hleaf_236
      else
        if hlt : idx < 248 then
          if hlt : idx < 242 then
            if hlt : idx < 239 then
              if hlt : idx < 238 then
                have h : idx = 237 := by omega
                subst h; exact hleaf_237
              else
                have h : idx = 238 := by omega
                subst h; exact hleaf_238
            else
              if hlt : idx < 240 then
                have h : idx = 239 := by omega
                subst h; exact hleaf_239
              else
                if hlt : idx < 241 then
                  have h : idx = 240 := by omega
                  subst h; exact hleaf_240
                else
                  have h : idx = 241 := by omega
                  subst h; exact hleaf_241
          else
            if hlt : idx < 245 then
              if hlt : idx < 243 then
                have h : idx = 242 := by omega
                subst h; exact hleaf_242
              else
                if hlt : idx < 244 then
                  have h : idx = 243 := by omega
                  subst h; exact hleaf_243
                else
                  have h : idx = 244 := by omega
                  subst h; exact hleaf_244
            else
              if hlt : idx < 246 then
                have h : idx = 245 := by omega
                subst h; exact hleaf_245
              else
                if hlt : idx < 247 then
                  have h : idx = 246 := by omega
                  subst h; exact hleaf_246
                else
                  have h : idx = 247 := by omega
                  subst h; exact hleaf_247
        else
          if hlt : idx < 253 then
            if hlt : idx < 250 then
              if hlt : idx < 249 then
                have h : idx = 248 := by omega
                subst h; exact hleaf_248
              else
                have h : idx = 249 := by omega
                subst h; exact hleaf_249
            else
              if hlt : idx < 251 then
                have h : idx = 250 := by omega
                subst h; exact hleaf_250
              else
                if hlt : idx < 252 then
                  have h : idx = 251 := by omega
                  subst h; exact hleaf_251
                else
                  have h : idx = 252 := by omega
                  subst h; exact hleaf_252
          else
            if hlt : idx < 256 then
              if hlt : idx < 254 then
                have h : idx = 253 := by omega
                subst h; exact hleaf_253
              else
                if hlt : idx < 255 then
                  have h : idx = 254 := by omega
                  subst h; exact hleaf_254
                else
                  have h : idx = 255 := by omega
                  subst h; exact hleaf_255
            else
              if hlt : idx < 257 then
                have h : idx = 256 := by omega
                subst h; exact hleaf_256
              else
                if hlt : idx < 258 then
                  have h : idx = 257 := by omega
                  subst h; exact hleaf_257
                else
                  have h : idx = 258 := by omega
                  subst h; exact hleaf_258
  else
    if hlt : idx < 302 then
      if hlt : idx < 280 then
        if hlt : idx < 269 then
          if hlt : idx < 264 then
            if hlt : idx < 261 then
              if hlt : idx < 260 then
                have h : idx = 259 := by omega
                subst h; exact hleaf_259
              else
                have h : idx = 260 := by omega
                subst h; exact hleaf_260
            else
              if hlt : idx < 262 then
                have h : idx = 261 := by omega
                subst h; exact hleaf_261
              else
                if hlt : idx < 263 then
                  have h : idx = 262 := by omega
                  subst h; exact hleaf_262
                else
                  have h : idx = 263 := by omega
                  subst h; exact hleaf_263
          else
            if hlt : idx < 266 then
              if hlt : idx < 265 then
                have h : idx = 264 := by omega
                subst h; exact hleaf_264
              else
                have h : idx = 265 := by omega
                subst h; exact hleaf_265
            else
              if hlt : idx < 267 then
                have h : idx = 266 := by omega
                subst h; exact hleaf_266
              else
                if hlt : idx < 268 then
                  have h : idx = 267 := by omega
                  subst h; exact hleaf_267
                else
                  have h : idx = 268 := by omega
                  subst h; exact hleaf_268
        else
          if hlt : idx < 274 then
            if hlt : idx < 271 then
              if hlt : idx < 270 then
                have h : idx = 269 := by omega
                subst h; exact hleaf_269
              else
                have h : idx = 270 := by omega
                subst h; exact hleaf_270
            else
              if hlt : idx < 272 then
                have h : idx = 271 := by omega
                subst h; exact hleaf_271
              else
                if hlt : idx < 273 then
                  have h : idx = 272 := by omega
                  subst h; exact hleaf_272
                else
                  have h : idx = 273 := by omega
                  subst h; exact hleaf_273
          else
            if hlt : idx < 277 then
              if hlt : idx < 275 then
                have h : idx = 274 := by omega
                subst h; exact hleaf_274
              else
                if hlt : idx < 276 then
                  have h : idx = 275 := by omega
                  subst h; exact hleaf_275
                else
                  have h : idx = 276 := by omega
                  subst h; exact hleaf_276
            else
              if hlt : idx < 278 then
                have h : idx = 277 := by omega
                subst h; exact hleaf_277
              else
                if hlt : idx < 279 then
                  have h : idx = 278 := by omega
                  subst h; exact hleaf_278
                else
                  have h : idx = 279 := by omega
                  subst h; exact hleaf_279
      else
        if hlt : idx < 291 then
          if hlt : idx < 285 then
            if hlt : idx < 282 then
              if hlt : idx < 281 then
                have h : idx = 280 := by omega
                subst h; exact hleaf_280
              else
                have h : idx = 281 := by omega
                subst h; exact hleaf_281
            else
              if hlt : idx < 283 then
                have h : idx = 282 := by omega
                subst h; exact hleaf_282
              else
                if hlt : idx < 284 then
                  have h : idx = 283 := by omega
                  subst h; exact hleaf_283
                else
                  have h : idx = 284 := by omega
                  subst h; exact hleaf_284
          else
            if hlt : idx < 288 then
              if hlt : idx < 286 then
                have h : idx = 285 := by omega
                subst h; exact hleaf_285
              else
                if hlt : idx < 287 then
                  have h : idx = 286 := by omega
                  subst h; exact hleaf_286
                else
                  have h : idx = 287 := by omega
                  subst h; exact hleaf_287
            else
              if hlt : idx < 289 then
                have h : idx = 288 := by omega
                subst h; exact hleaf_288
              else
                if hlt : idx < 290 then
                  have h : idx = 289 := by omega
                  subst h; exact hleaf_289
                else
                  have h : idx = 290 := by omega
                  subst h; exact hleaf_290
        else
          if hlt : idx < 296 then
            if hlt : idx < 293 then
              if hlt : idx < 292 then
                have h : idx = 291 := by omega
                subst h; exact hleaf_291
              else
                have h : idx = 292 := by omega
                subst h; exact hleaf_292
            else
              if hlt : idx < 294 then
                have h : idx = 293 := by omega
                subst h; exact hleaf_293
              else
                if hlt : idx < 295 then
                  have h : idx = 294 := by omega
                  subst h; exact hleaf_294
                else
                  have h : idx = 295 := by omega
                  subst h; exact hleaf_295
          else
            if hlt : idx < 299 then
              if hlt : idx < 297 then
                have h : idx = 296 := by omega
                subst h; exact hleaf_296
              else
                if hlt : idx < 298 then
                  have h : idx = 297 := by omega
                  subst h; exact hleaf_297
                else
                  have h : idx = 298 := by omega
                  subst h; exact hleaf_298
            else
              if hlt : idx < 300 then
                have h : idx = 299 := by omega
                subst h; exact hleaf_299
              else
                if hlt : idx < 301 then
                  have h : idx = 300 := by omega
                  subst h; exact hleaf_300
                else
                  have h : idx = 301 := by omega
                  subst h; exact hleaf_301
    else
      if hlt : idx < 324 then
        if hlt : idx < 313 then
          if hlt : idx < 307 then
            if hlt : idx < 304 then
              if hlt : idx < 303 then
                have h : idx = 302 := by omega
                subst h; exact hleaf_302
              else
                have h : idx = 303 := by omega
                subst h; exact hleaf_303
            else
              if hlt : idx < 305 then
                have h : idx = 304 := by omega
                subst h; exact hleaf_304
              else
                if hlt : idx < 306 then
                  have h : idx = 305 := by omega
                  subst h; exact hleaf_305
                else
                  have h : idx = 306 := by omega
                  subst h; exact hleaf_306
          else
            if hlt : idx < 310 then
              if hlt : idx < 308 then
                have h : idx = 307 := by omega
                subst h; exact hleaf_307
              else
                if hlt : idx < 309 then
                  have h : idx = 308 := by omega
                  subst h; exact hleaf_308
                else
                  have h : idx = 309 := by omega
                  subst h; exact hleaf_309
            else
              if hlt : idx < 311 then
                have h : idx = 310 := by omega
                subst h; exact hleaf_310
              else
                if hlt : idx < 312 then
                  have h : idx = 311 := by omega
                  subst h; exact hleaf_311
                else
                  have h : idx = 312 := by omega
                  subst h; exact hleaf_312
        else
          if hlt : idx < 318 then
            if hlt : idx < 315 then
              if hlt : idx < 314 then
                have h : idx = 313 := by omega
                subst h; exact hleaf_313
              else
                have h : idx = 314 := by omega
                subst h; exact hleaf_314
            else
              if hlt : idx < 316 then
                have h : idx = 315 := by omega
                subst h; exact hleaf_315
              else
                if hlt : idx < 317 then
                  have h : idx = 316 := by omega
                  subst h; exact hleaf_316
                else
                  have h : idx = 317 := by omega
                  subst h; exact hleaf_317
          else
            if hlt : idx < 321 then
              if hlt : idx < 319 then
                have h : idx = 318 := by omega
                subst h; exact hleaf_318
              else
                if hlt : idx < 320 then
                  have h : idx = 319 := by omega
                  subst h; exact hleaf_319
                else
                  have h : idx = 320 := by omega
                  subst h; exact hleaf_320
            else
              if hlt : idx < 322 then
                have h : idx = 321 := by omega
                subst h; exact hleaf_321
              else
                if hlt : idx < 323 then
                  have h : idx = 322 := by omega
                  subst h; exact hleaf_322
                else
                  have h : idx = 323 := by omega
                  subst h; exact hleaf_323
      else
        if hlt : idx < 335 then
          if hlt : idx < 329 then
            if hlt : idx < 326 then
              if hlt : idx < 325 then
                have h : idx = 324 := by omega
                subst h; exact hleaf_324
              else
                have h : idx = 325 := by omega
                subst h; exact hleaf_325
            else
              if hlt : idx < 327 then
                have h : idx = 326 := by omega
                subst h; exact hleaf_326
              else
                if hlt : idx < 328 then
                  have h : idx = 327 := by omega
                  subst h; exact hleaf_327
                else
                  have h : idx = 328 := by omega
                  subst h; exact hleaf_328
          else
            if hlt : idx < 332 then
              if hlt : idx < 330 then
                have h : idx = 329 := by omega
                subst h; exact hleaf_329
              else
                if hlt : idx < 331 then
                  have h : idx = 330 := by omega
                  subst h; exact hleaf_330
                else
                  have h : idx = 331 := by omega
                  subst h; exact hleaf_331
            else
              if hlt : idx < 333 then
                have h : idx = 332 := by omega
                subst h; exact hleaf_332
              else
                if hlt : idx < 334 then
                  have h : idx = 333 := by omega
                  subst h; exact hleaf_333
                else
                  have h : idx = 334 := by omega
                  subst h; exact hleaf_334
        else
          if hlt : idx < 340 then
            if hlt : idx < 337 then
              if hlt : idx < 336 then
                have h : idx = 335 := by omega
                subst h; exact hleaf_335
              else
                have h : idx = 336 := by omega
                subst h; exact hleaf_336
            else
              if hlt : idx < 338 then
                have h : idx = 337 := by omega
                subst h; exact hleaf_337
              else
                if hlt : idx < 339 then
                  have h : idx = 338 := by omega
                  subst h; exact hleaf_338
                else
                  have h : idx = 339 := by omega
                  subst h; exact hleaf_339
          else
            if hlt : idx < 343 then
              if hlt : idx < 341 then
                have h : idx = 340 := by omega
                subst h; exact hleaf_340
              else
                if hlt : idx < 342 then
                  have h : idx = 341 := by omega
                  subst h; exact hleaf_341
                else
                  have h : idx = 342 := by omega
                  subst h; exact hleaf_342
            else
              if hlt : idx < 344 then
                have h : idx = 343 := by omega
                subst h; exact hleaf_343
              else
                if hlt : idx < 345 then
                  have h : idx = 344 := by omega
                  subst h; exact hleaf_344
                else
                  have h : idx = 345 := by omega
                  subst h; exact hleaf_345

end SquareSite.Upper.Tile4x5
