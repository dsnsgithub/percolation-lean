module

public import SquareSite.Upper.DiffSub.Cert3x4Flows_2_0
public import SquareSite.Upper.DiffSub.Cert3x4Flows_2_1
public import SquareSite.Upper.DiffSub.Cert3x4Flows_2_2

set_option maxRecDepth 200000

@[expose] public section

namespace SquareSite.Upper.DiffSub.Cert3x4

def flowModes34_2 : List (List (ℕ × ℤ)) := [flow34_2_0, flow34_2_1, flow34_2_2, flow34_2_3, flow34_2_4, flow34_2_5, flow34_2_6, flow34_2_7, flow34_2_8, flow34_2_9, flow34_2_10, flow34_2_11, flow34_2_12, flow34_2_13, flow34_2_14, flow34_2_15, flow34_2_16, flow34_2_17]

private def bv0s_2 : Fin 18 → ℕ → ℕ → ℕ → ℤ
  | ⟨0, _⟩ => bv0_2_0
  | ⟨1, _⟩ => bv0_2_1
  | ⟨2, _⟩ => bv0_2_2
  | ⟨3, _⟩ => bv0_2_3
  | ⟨4, _⟩ => bv0_2_4
  | ⟨5, _⟩ => bv0_2_5
  | ⟨6, _⟩ => bv0_2_6
  | ⟨7, _⟩ => bv0_2_7
  | ⟨8, _⟩ => bv0_2_8
  | ⟨9, _⟩ => bv0_2_9
  | ⟨10, _⟩ => bv0_2_10
  | ⟨11, _⟩ => bv0_2_11
  | ⟨12, _⟩ => bv0_2_12
  | ⟨13, _⟩ => bv0_2_13
  | ⟨14, _⟩ => bv0_2_14
  | ⟨15, _⟩ => bv0_2_15
  | ⟨16, _⟩ => bv0_2_16
  | ⟨17, _⟩ => bv0_2_17
  | ⟨_ + 18, h⟩ => absurd h (by omega)

private def bv1s_2 : Fin 18 → ℕ → ℕ → ℕ → ℤ
  | ⟨0, _⟩ => bv1_2_0
  | ⟨1, _⟩ => bv1_2_1
  | ⟨2, _⟩ => bv1_2_2
  | ⟨3, _⟩ => bv1_2_3
  | ⟨4, _⟩ => bv1_2_4
  | ⟨5, _⟩ => bv1_2_5
  | ⟨6, _⟩ => bv1_2_6
  | ⟨7, _⟩ => bv1_2_7
  | ⟨8, _⟩ => bv1_2_8
  | ⟨9, _⟩ => bv1_2_9
  | ⟨10, _⟩ => bv1_2_10
  | ⟨11, _⟩ => bv1_2_11
  | ⟨12, _⟩ => bv1_2_12
  | ⟨13, _⟩ => bv1_2_13
  | ⟨14, _⟩ => bv1_2_14
  | ⟨15, _⟩ => bv1_2_15
  | ⟨16, _⟩ => bv1_2_16
  | ⟨17, _⟩ => bv1_2_17
  | ⟨_ + 18, h⟩ => absurd h (by omega)

theorem hflows34_2 : checkIntervalFlows M34 iw2 buckets34 hasseEdges34.length hasseTrie34 flowModes34_2 = true := by
  have hlen : hasseEdges34.length = 4692 := rfl
  refine checkIntervalFlows_of_mode_matches (M := M34) (by decide) iw2 buckets34 hbuckets34_ok
    hasseEdges34 (by decide) hhasseEdges34_lt hasseDec34 hhasseDec34 bv0s_2 bv1s_2 ?_ ?_ flowModes34_2 rfl ?_
  · intro ⟨m, hm⟩ a ha c hc d hd
    match m with
    | 0 => exact (checkBVal0Mode_spec hbv0_2_0 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 0 0) (hbPoly0_2 a ha c hc d hd))
    | 1 => exact (checkBVal0Mode_spec hbv0_2_1 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 1 0) (hbPoly0_2 a ha c hc d hd))
    | 2 => exact (checkBVal0Mode_spec hbv0_2_2 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 2 0) (hbPoly0_2 a ha c hc d hd))
    | 3 => exact (checkBVal0Mode_spec hbv0_2_3 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 3 0) (hbPoly0_2 a ha c hc d hd))
    | 4 => exact (checkBVal0Mode_spec hbv0_2_4 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 4 0) (hbPoly0_2 a ha c hc d hd))
    | 5 => exact (checkBVal0Mode_spec hbv0_2_5 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 5 0) (hbPoly0_2 a ha c hc d hd))
    | 6 => exact (checkBVal0Mode_spec hbv0_2_6 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 6 0) (hbPoly0_2 a ha c hc d hd))
    | 7 => exact (checkBVal0Mode_spec hbv0_2_7 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 7 0) (hbPoly0_2 a ha c hc d hd))
    | 8 => exact (checkBVal0Mode_spec hbv0_2_8 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 8 0) (hbPoly0_2 a ha c hc d hd))
    | 9 => exact (checkBVal0Mode_spec hbv0_2_9 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 9 0) (hbPoly0_2 a ha c hc d hd))
    | 10 => exact (checkBVal0Mode_spec hbv0_2_10 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 10 0) (hbPoly0_2 a ha c hc d hd))
    | 11 => exact (checkBVal0Mode_spec hbv0_2_11 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 11 0) (hbPoly0_2 a ha c hc d hd))
    | 12 => exact (checkBVal0Mode_spec hbv0_2_12 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 12 0) (hbPoly0_2 a ha c hc d hd))
    | 13 => exact (checkBVal0Mode_spec hbv0_2_13 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 13 0) (hbPoly0_2 a ha c hc d hd))
    | 14 => exact (checkBVal0Mode_spec hbv0_2_14 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 14 0) (hbPoly0_2 a ha c hc d hd))
    | 15 => exact (checkBVal0Mode_spec hbv0_2_15 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 15 0) (hbPoly0_2 a ha c hc d hd))
    | 16 => exact (checkBVal0Mode_spec hbv0_2_16 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 16 0) (hbPoly0_2 a ha c hc d hd))
    | 17 => exact (checkBVal0Mode_spec hbv0_2_17 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 17 0) (hbPoly0_2 a ha c hc d hd))
    | _ + 18 => omega
  · intro ⟨m, hm⟩ a ha c hc d hd
    match m with
    | 0 => exact (checkBVal1Mode_spec hbv1_2_0 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 0 0) (hbPoly1_2 a ha c hc d hd))
    | 1 => exact (checkBVal1Mode_spec hbv1_2_1 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 1 0) (hbPoly1_2 a ha c hc d hd))
    | 2 => exact (checkBVal1Mode_spec hbv1_2_2 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 2 0) (hbPoly1_2 a ha c hc d hd))
    | 3 => exact (checkBVal1Mode_spec hbv1_2_3 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 3 0) (hbPoly1_2 a ha c hc d hd))
    | 4 => exact (checkBVal1Mode_spec hbv1_2_4 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 4 0) (hbPoly1_2 a ha c hc d hd))
    | 5 => exact (checkBVal1Mode_spec hbv1_2_5 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 5 0) (hbPoly1_2 a ha c hc d hd))
    | 6 => exact (checkBVal1Mode_spec hbv1_2_6 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 6 0) (hbPoly1_2 a ha c hc d hd))
    | 7 => exact (checkBVal1Mode_spec hbv1_2_7 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 7 0) (hbPoly1_2 a ha c hc d hd))
    | 8 => exact (checkBVal1Mode_spec hbv1_2_8 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 8 0) (hbPoly1_2 a ha c hc d hd))
    | 9 => exact (checkBVal1Mode_spec hbv1_2_9 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 9 0) (hbPoly1_2 a ha c hc d hd))
    | 10 => exact (checkBVal1Mode_spec hbv1_2_10 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 10 0) (hbPoly1_2 a ha c hc d hd))
    | 11 => exact (checkBVal1Mode_spec hbv1_2_11 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 11 0) (hbPoly1_2 a ha c hc d hd))
    | 12 => exact (checkBVal1Mode_spec hbv1_2_12 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 12 0) (hbPoly1_2 a ha c hc d hd))
    | 13 => exact (checkBVal1Mode_spec hbv1_2_13 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 13 0) (hbPoly1_2 a ha c hc d hd))
    | 14 => exact (checkBVal1Mode_spec hbv1_2_14 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 14 0) (hbPoly1_2 a ha c hc d hd))
    | 15 => exact (checkBVal1Mode_spec hbv1_2_15 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 15 0) (hbPoly1_2 a ha c hc d hd))
    | 16 => exact (checkBVal1Mode_spec hbv1_2_16 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 16 0) (hbPoly1_2 a ha c hc d hd))
    | 17 => exact (checkBVal1Mode_spec hbv1_2_17 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 17 0) (hbPoly1_2 a ha c hc d hd))
    | _ + 18 => omega
  · intro m hm
    rw [hlen]
    match m with
    | 0 => exact hflow34_2_0
    | 1 => exact hflow34_2_1
    | 2 => exact hflow34_2_2
    | 3 => exact hflow34_2_3
    | 4 => exact hflow34_2_4
    | 5 => exact hflow34_2_5
    | 6 => exact hflow34_2_6
    | 7 => exact hflow34_2_7
    | 8 => exact hflow34_2_8
    | 9 => exact hflow34_2_9
    | 10 => exact hflow34_2_10
    | 11 => exact hflow34_2_11
    | 12 => exact hflow34_2_12
    | 13 => exact hflow34_2_13
    | 14 => exact hflow34_2_14
    | 15 => exact hflow34_2_15
    | 16 => exact hflow34_2_16
    | 17 => exact hflow34_2_17
    | _ + 18 => omega

end SquareSite.Upper.DiffSub.Cert3x4
