import SquareSite.V4.CapProof
import SquareSite.V4.Data.Root
import SquareSite.V4.Data.Cap0
import SquareSite.V4.Data.Cap1
import SquareSite.V4.Data.Cap2
import SquareSite.V4.Data.Cap3
import SquareSite.V4.Data.Cap4
import SquareSite.V4.Data.Cap5
import SquareSite.V4.Data.Cap6
import SquareSite.V4.Data.Cap7
import SquareSite.V4.Data.Cap8
import SquareSite.V4.Data.Cap9
import SquareSite.V4.Data.Cap10
import SquareSite.V4.Data.Cap11
import SquareSite.V4.Data.Cap12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
open Packed
theorem cap : Capped book := by
  apply cap_book (Parts.branch (Parts.branch (Parts.branch (Parts.branch part0 part1) (Parts.branch part2 part3)) (Parts.branch (Parts.branch part4 part5) (Parts.branch part6 part7))) (Parts.branch (Parts.branch (Parts.branch part8 part9) (Parts.branch part10 part11)) (Parts.branch (Parts.branch part12 part12) (Parts.branch part12 part12))))
  exact (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨capped0,capped1⟩),(Bool.and_eq_true_iff.mpr ⟨capped2,capped3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨capped4,capped5⟩),(Bool.and_eq_true_iff.mpr ⟨capped6,capped7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨capped8,capped9⟩),(Bool.and_eq_true_iff.mpr ⟨capped10,capped11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨capped12,capped12⟩),(Bool.and_eq_true_iff.mpr ⟨capped12,capped12⟩)⟩)⟩)⟩)
theorem empty : book 0 = 0 := by decide +kernel
end V4.Data
#print axioms V4.Data.cap
#print axioms V4.Data.empty

