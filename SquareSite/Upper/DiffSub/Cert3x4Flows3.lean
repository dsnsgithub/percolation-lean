module

public import SquareSite.Upper.DiffSub.Cert3x4Flows_3_0
public import SquareSite.Upper.DiffSub.Cert3x4Flows_3_1
public import SquareSite.Upper.DiffSub.Cert3x4Flows_3_2

set_option maxRecDepth 200000

@[expose] public section

namespace SquareSite.Upper.DiffSub.Cert3x4

def flowModes34_3 : List (List (ℕ × ℤ)) := [flow34_3_0, flow34_3_1, flow34_3_2, flow34_3_3, flow34_3_4, flow34_3_5, flow34_3_6, flow34_3_7, flow34_3_8, flow34_3_9, flow34_3_10, flow34_3_11, flow34_3_12, flow34_3_13, flow34_3_14, flow34_3_15, flow34_3_16, flow34_3_17]

private def bv0s_3 : Fin 18 → ℕ → ℕ → ℕ → ℤ
  | ⟨0, _⟩ => bv0_3_0
  | ⟨1, _⟩ => bv0_3_1
  | ⟨2, _⟩ => bv0_3_2
  | ⟨3, _⟩ => bv0_3_3
  | ⟨4, _⟩ => bv0_3_4
  | ⟨5, _⟩ => bv0_3_5
  | ⟨6, _⟩ => bv0_3_6
  | ⟨7, _⟩ => bv0_3_7
  | ⟨8, _⟩ => bv0_3_8
  | ⟨9, _⟩ => bv0_3_9
  | ⟨10, _⟩ => bv0_3_10
  | ⟨11, _⟩ => bv0_3_11
  | ⟨12, _⟩ => bv0_3_12
  | ⟨13, _⟩ => bv0_3_13
  | ⟨14, _⟩ => bv0_3_14
  | ⟨15, _⟩ => bv0_3_15
  | ⟨16, _⟩ => bv0_3_16
  | ⟨17, _⟩ => bv0_3_17
  | ⟨_ + 18, h⟩ => absurd h (by omega)

private def bv1s_3 : Fin 18 → ℕ → ℕ → ℕ → ℤ
  | ⟨0, _⟩ => bv1_3_0
  | ⟨1, _⟩ => bv1_3_1
  | ⟨2, _⟩ => bv1_3_2
  | ⟨3, _⟩ => bv1_3_3
  | ⟨4, _⟩ => bv1_3_4
  | ⟨5, _⟩ => bv1_3_5
  | ⟨6, _⟩ => bv1_3_6
  | ⟨7, _⟩ => bv1_3_7
  | ⟨8, _⟩ => bv1_3_8
  | ⟨9, _⟩ => bv1_3_9
  | ⟨10, _⟩ => bv1_3_10
  | ⟨11, _⟩ => bv1_3_11
  | ⟨12, _⟩ => bv1_3_12
  | ⟨13, _⟩ => bv1_3_13
  | ⟨14, _⟩ => bv1_3_14
  | ⟨15, _⟩ => bv1_3_15
  | ⟨16, _⟩ => bv1_3_16
  | ⟨17, _⟩ => bv1_3_17
  | ⟨_ + 18, h⟩ => absurd h (by omega)

theorem hflows34_3 : checkIntervalFlows M34 iw3 buckets34 hasseEdges34.length hasseTrie34 flowModes34_3 = true := by
  have hlen : hasseEdges34.length = 4692 := rfl
  refine checkIntervalFlows_of_mode_matches (M := M34) (by decide) iw3 buckets34 hbuckets34_ok
    hasseEdges34 (by decide) hhasseEdges34_lt hasseDec34 hhasseDec34 bv0s_3 bv1s_3 ?_ ?_ flowModes34_3 rfl ?_
  · intro ⟨m, hm⟩ a ha c hc d hd
    match m with
    | 0 => exact (checkBVal0Mode_spec hbv0_3_0 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 0 0) (hbPoly0_3 a ha c hc d hd))
    | 1 => exact (checkBVal0Mode_spec hbv0_3_1 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 1 0) (hbPoly0_3 a ha c hc d hd))
    | 2 => exact (checkBVal0Mode_spec hbv0_3_2 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 2 0) (hbPoly0_3 a ha c hc d hd))
    | 3 => exact (checkBVal0Mode_spec hbv0_3_3 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 3 0) (hbPoly0_3 a ha c hc d hd))
    | 4 => exact (checkBVal0Mode_spec hbv0_3_4 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 4 0) (hbPoly0_3 a ha c hc d hd))
    | 5 => exact (checkBVal0Mode_spec hbv0_3_5 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 5 0) (hbPoly0_3 a ha c hc d hd))
    | 6 => exact (checkBVal0Mode_spec hbv0_3_6 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 6 0) (hbPoly0_3 a ha c hc d hd))
    | 7 => exact (checkBVal0Mode_spec hbv0_3_7 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 7 0) (hbPoly0_3 a ha c hc d hd))
    | 8 => exact (checkBVal0Mode_spec hbv0_3_8 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 8 0) (hbPoly0_3 a ha c hc d hd))
    | 9 => exact (checkBVal0Mode_spec hbv0_3_9 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 9 0) (hbPoly0_3 a ha c hc d hd))
    | 10 => exact (checkBVal0Mode_spec hbv0_3_10 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 10 0) (hbPoly0_3 a ha c hc d hd))
    | 11 => exact (checkBVal0Mode_spec hbv0_3_11 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 11 0) (hbPoly0_3 a ha c hc d hd))
    | 12 => exact (checkBVal0Mode_spec hbv0_3_12 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 12 0) (hbPoly0_3 a ha c hc d hd))
    | 13 => exact (checkBVal0Mode_spec hbv0_3_13 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 13 0) (hbPoly0_3 a ha c hc d hd))
    | 14 => exact (checkBVal0Mode_spec hbv0_3_14 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 14 0) (hbPoly0_3 a ha c hc d hd))
    | 15 => exact (checkBVal0Mode_spec hbv0_3_15 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 15 0) (hbPoly0_3 a ha c hc d hd))
    | 16 => exact (checkBVal0Mode_spec hbv0_3_16 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 16 0) (hbPoly0_3 a ha c hc d hd))
    | 17 => exact (checkBVal0Mode_spec hbv0_3_17 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 17 0) (hbPoly0_3 a ha c hc d hd))
    | _ + 18 => omega
  · intro ⟨m, hm⟩ a ha c hc d hd
    match m with
    | 0 => exact (checkBVal1Mode_spec hbv1_3_0 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 0 0) (hbPoly1_3 a ha c hc d hd))
    | 1 => exact (checkBVal1Mode_spec hbv1_3_1 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 1 0) (hbPoly1_3 a ha c hc d hd))
    | 2 => exact (checkBVal1Mode_spec hbv1_3_2 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 2 0) (hbPoly1_3 a ha c hc d hd))
    | 3 => exact (checkBVal1Mode_spec hbv1_3_3 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 3 0) (hbPoly1_3 a ha c hc d hd))
    | 4 => exact (checkBVal1Mode_spec hbv1_3_4 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 4 0) (hbPoly1_3 a ha c hc d hd))
    | 5 => exact (checkBVal1Mode_spec hbv1_3_5 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 5 0) (hbPoly1_3 a ha c hc d hd))
    | 6 => exact (checkBVal1Mode_spec hbv1_3_6 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 6 0) (hbPoly1_3 a ha c hc d hd))
    | 7 => exact (checkBVal1Mode_spec hbv1_3_7 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 7 0) (hbPoly1_3 a ha c hc d hd))
    | 8 => exact (checkBVal1Mode_spec hbv1_3_8 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 8 0) (hbPoly1_3 a ha c hc d hd))
    | 9 => exact (checkBVal1Mode_spec hbv1_3_9 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 9 0) (hbPoly1_3 a ha c hc d hd))
    | 10 => exact (checkBVal1Mode_spec hbv1_3_10 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 10 0) (hbPoly1_3 a ha c hc d hd))
    | 11 => exact (checkBVal1Mode_spec hbv1_3_11 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 11 0) (hbPoly1_3 a ha c hc d hd))
    | 12 => exact (checkBVal1Mode_spec hbv1_3_12 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 12 0) (hbPoly1_3 a ha c hc d hd))
    | 13 => exact (checkBVal1Mode_spec hbv1_3_13 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 13 0) (hbPoly1_3 a ha c hc d hd))
    | 14 => exact (checkBVal1Mode_spec hbv1_3_14 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 14 0) (hbPoly1_3 a ha c hc d hd))
    | 15 => exact (checkBVal1Mode_spec hbv1_3_15 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 15 0) (hbPoly1_3 a ha c hc d hd))
    | 16 => exact (checkBVal1Mode_spec hbv1_3_16 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 16 0) (hbPoly1_3 a ha c hc d hd))
    | 17 => exact (checkBVal1Mode_spec hbv1_3_17 a ha c hc d hd).trans (congrArg (fun l ↦ l.getD 17 0) (hbPoly1_3 a ha c hc d hd))
    | _ + 18 => omega
  · intro m hm
    rw [hlen]
    match m with
    | 0 => exact hflow34_3_0
    | 1 => exact hflow34_3_1
    | 2 => exact hflow34_3_2
    | 3 => exact hflow34_3_3
    | 4 => exact hflow34_3_4
    | 5 => exact hflow34_3_5
    | 6 => exact hflow34_3_6
    | 7 => exact hflow34_3_7
    | 8 => exact hflow34_3_8
    | 9 => exact hflow34_3_9
    | 10 => exact hflow34_3_10
    | 11 => exact hflow34_3_11
    | 12 => exact hflow34_3_12
    | 13 => exact hflow34_3_13
    | 14 => exact hflow34_3_14
    | 15 => exact hflow34_3_15
    | 16 => exact hflow34_3_16
    | 17 => exact hflow34_3_17
    | _ + 18 => omega

end SquareSite.Upper.DiffSub.Cert3x4
