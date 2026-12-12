import SquareSite.Upper.Tile4x5FusedHist

namespace SquareSite.Upper.Tile4x5FusedSplit
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5FusedHist

def checkStepN1Range (st : Tile4x5Engine.QuadStep4x5) (b : DegDBasis) (off : ℕ) (ft : FTrie) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let n1 := lo + k
    checkStepAt st b off n1 (ft.get n1) 13 &&
    checkStepN1Range st b off ft lo k

theorem checkStepN1_step {st : Tile4x5Engine.QuadStep4x5} {b : DegDBasis} {off : ℕ} {ft : FTrie} {lo n : ℕ}
    (hlo : checkStepN1 st b off ft lo = true)
    (hrng : checkStepN1Range st b off ft lo n = true) :
    checkStepN1 st b off ft (lo + n) = true := by
  induction n with
  | zero => simpa using hlo
  | succ k ih =>
    simp only [checkStepN1Range, Bool.and_eq_true] at hrng
    rw [← Nat.add_assoc]
    simp only [checkStepN1, Bool.and_eq_true]
    exact ⟨hrng.1, ih hrng.2⟩

theorem checkFusedStep_of_7 {st : Tile4x5Engine.QuadStep4x5} {b : DegDBasis} {off : ℕ} {ft : FTrie}
    (hoff : decide (off + (b.D + 1) ≤ totalModes) = true)
    (h0 : checkStepN1Range st b off ft 0 3 = true)
    (h1 : checkStepN1Range st b off ft 3 3 = true)
    (h2 : checkStepN1Range st b off ft 6 3 = true)
    (h3 : checkStepN1Range st b off ft 9 3 = true)
    (h4 : checkStepN1Range st b off ft 12 3 = true)
    (h5 : checkStepN1Range st b off ft 15 3 = true)
    (h6 : checkStepN1Range st b off ft 18 3 = true) :
    checkFusedStep st b off ft = true := by
  unfold checkFusedStep
  rw [hoff, Bool.true_and]
  have a0 : checkStepN1 st b off ft 0 = true := rfl
  have a1 := checkStepN1_step a0 h0
  have a2 := checkStepN1_step a1 h1
  have a3 := checkStepN1_step a2 h2
  have a4 := checkStepN1_step a3 h3
  have a5 := checkStepN1_step a4 h4
  have a6 := checkStepN1_step a5 h5
  exact checkStepN1_step a6 h6

end SquareSite.Upper.Tile4x5FusedSplit
