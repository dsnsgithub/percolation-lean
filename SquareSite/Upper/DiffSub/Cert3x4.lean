module

public import SquareSite.Upper.DiffSub.Cert3x4Reps
import SquareSite.Upper.DiffSub.Cert3x4RepSym0
import SquareSite.Upper.DiffSub.Cert3x4RepSym1
import SquareSite.Upper.DiffSub.Cert3x4RepSym2
import SquareSite.Upper.DiffSub.Cert3x4RepSym3
import SquareSite.Upper.DiffSub.Cert3x4Buckets
import SquareSite.Upper.DiffSub.Cert3x4Flows0
import SquareSite.Upper.DiffSub.Cert3x4Flows1
import SquareSite.Upper.DiffSub.Cert3x4Flows2
import SquareSite.Upper.DiffSub.Cert3x4Flows3
import SquareSite.Upper.DiffSub.Cert3x4Flows4

set_option maxRecDepth 200000

@[expose] public section

namespace SquareSite.Upper.DiffSub.Cert3x4

private theorem list_extract_split {α : Type*} (l : List α) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    l.extract a c = l.extract a b ++ l.extract b c := by
  simp only [List.extract_eq_drop_take]
  have h1 : c - a = (b - a) + (c - b) := by omega
  rw [h1, List.take_add, List.drop_drop, show a + (b - a) = b by omega]

theorem hrepSymSigs34 : checkRepSymSigs reps34 repSymSigs34 = true := by
  unfold checkRepSymSigs
  rw [Bool.and_eq_true]
  refine ⟨rfl, ?_⟩
  have hlen : (reps34.zip repSymSigs34).length = 993 := rfl
  have heq : reps34.zip repSymSigs34 =
      ((reps34.zip repSymSigs34).extract 0 249 ++
       (reps34.zip repSymSigs34).extract 249 498) ++
      ((reps34.zip repSymSigs34).extract 498 747 ++
       (reps34.zip repSymSigs34).extract 747 993) := by
    rw [← list_extract_split _ 0 249 498 (by omega) (by omega),
        ← list_extract_split _ 498 747 993 (by omega) (by omega),
        ← list_extract_split _ 0 498 993 (by omega) (by omega)]
    simp [List.extract_eq_drop_take, hlen]
  rw [heq]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨hrepSymSigs34_0, hrepSymSigs34_1⟩, ⟨hrepSymSigs34_2, hrepSymSigs34_3⟩⟩

theorem interval_step_0 {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2500 / 5000 : ℝ) (5 / 10 : ℝ) (torusCycleInd n) ≤
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2612 / 5000 : ℝ) (4 / 10 : ℝ) (torusCycleInd n) :=
  interval_monotone_of_cert (M := M34) (by decide) reps34 rfl repSigs34 hrepSigs34
    repSymSigs34 hrepSymSigs34 buckets34 allPairs34 hpairSigs34 hbuckets34
    hasseEdges34 hhasse34 iw0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) flowModes34_0 hflows34_0 hn

theorem interval_step_1 {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2612 / 5000 : ℝ) (4 / 10 : ℝ) (torusCycleInd n) ≤
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2725 / 5000 : ℝ) (3 / 10 : ℝ) (torusCycleInd n) :=
  interval_monotone_of_cert (M := M34) (by decide) reps34 rfl repSigs34 hrepSigs34
    repSymSigs34 hrepSymSigs34 buckets34 allPairs34 hpairSigs34 hbuckets34
    hasseEdges34 hhasse34 iw1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) flowModes34_1 hflows34_1 hn

theorem interval_step_2 {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2725 / 5000 : ℝ) (3 / 10 : ℝ) (torusCycleInd n) ≤
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2838 / 5000 : ℝ) (2 / 10 : ℝ) (torusCycleInd n) :=
  interval_monotone_of_cert (M := M34) (by decide) reps34 rfl repSigs34 hrepSigs34
    repSymSigs34 hrepSymSigs34 buckets34 allPairs34 hpairSigs34 hbuckets34
    hasseEdges34 hhasse34 iw2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) flowModes34_2 hflows34_2 hn

theorem interval_step_3 {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2838 / 5000 : ℝ) (2 / 10 : ℝ) (torusCycleInd n) ≤
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2951 / 5000 : ℝ) (1 / 10 : ℝ) (torusCycleInd n) :=
  interval_monotone_of_cert (M := M34) (by decide) reps34 rfl repSigs34 hrepSigs34
    repSymSigs34 hrepSymSigs34 buckets34 allPairs34 hpairSigs34 hbuckets34
    hasseEdges34 hhasse34 iw3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) flowModes34_3 hflows34_3 hn

theorem interval_step_4 {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2951 / 5000 : ℝ) (1 / 10 : ℝ) (torusCycleInd n) ≤
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (3061 / 5000 : ℝ) (0 / 10 : ℝ) (torusCycleInd n) :=
  interval_monotone_of_cert (M := M34) (by decide) reps34 rfl repSigs34 hrepSigs34
    repSymSigs34 hrepSymSigs34 buckets34 allPairs34 hpairSigs34 hbuckets34
    hasseEdges34 hhasse34 iw4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) flowModes34_4 hflows34_4 hn

/-- Pure-kernel Lean 4 proof of `p_c(ℤ²_site) ≤ 3061 / 5000 = 0.6122` via `3×4`
overlapping-tile differential substitution. -/
theorem critical_upper_bound_3x4 :
    (SquareSite.criticalProbability : ℝ) ≤ 3061 / 5000 := by
  let p : unitInterval := ⟨3061 / 5000, by norm_num, by norm_num⟩
  have hge : ∀ (n : ℕ) [NeZero n], 6 ≤ n →
      (1 / 2 : ℝ) ≤ switchMean (Finset.univ : Finset (Torus n)) Finset.univ (p : ℝ) 0 (torusCycleInd n) := by
    intro n _ hn
    have h0 : (1 / 2 : ℝ) ≤
        switchMean (Finset.univ : Finset (Torus n)) Finset.univ (2500 / 5000 : ℝ) (5 / 10 : ℝ) (torusCycleInd n) := by
      have hhalf := half_le_switchMean_torusCycle (n := n)
      convert hhalf using 2 <;> norm_num
    have hchain :=
      le_trans h0 (le_trans (interval_step_0 hn) (le_trans (interval_step_1 hn)
        (le_trans (interval_step_2 hn) (le_trans (interval_step_3 hn) (interval_step_4 hn)))))
    convert hchain using 2 <;> norm_num
  exact criticalProbability_le_of_torusCycle p 6 hge

end SquareSite.Upper.DiffSub.Cert3x4
