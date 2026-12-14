import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes5 (j : Nat) : Tags := [tag160,tag161,tag162,tag163,tag164,tag165,tag166,tag167,tag168,tag169,tag170,tag171,tag172,tag173,tag174,tag175,tag176,tag177,tag178,tag179,tag180,tag181,tag182,tag183,tag184,tag185,tag186,tag187,tag188,tag189,tag190,tag191].getD j zeroTags
#kernel_true V4.Data.yr5x0 : oneGroup codes5 5 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr5x1 : oneGroup codes5 5 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr5x2 : oneGroup codes5 5 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr5x3 : oneGroup codes5 5 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr5x4 : oneGroup codes5 5 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr5x5 : oneGroup codes5 5 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr5x6 : oneGroup codes5 5 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr5x7 : oneGroup codes5 5 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr5x8 : oneGroup codes5 5 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr5x9 : oneGroup codes5 5 5 addresses V4.Data.seq 9
theorem V4.Data.y5g0 : inspectGroups codes5 5 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr5x0,inspectGroups]
  rfl
theorem V4.Data.y5g1 : inspectGroups codes5 5 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr5x1,y5g0]
  rfl
theorem V4.Data.y5g2 : inspectGroups codes5 5 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr5x2,y5g1]
  rfl
theorem V4.Data.y5g3 : inspectGroups codes5 5 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr5x3,y5g2]
  rfl
theorem V4.Data.y5g4 : inspectGroups codes5 5 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr5x4,y5g3]
  rfl
theorem V4.Data.y5g5 : inspectGroups codes5 5 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr5x5,y5g4]
  rfl
theorem V4.Data.y5g6 : inspectGroups codes5 5 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr5x6,y5g5]
  rfl
theorem V4.Data.y5g7 : inspectGroups codes5 5 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr5x7,y5g6]
  rfl
theorem V4.Data.y5g8 : inspectGroups codes5 5 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr5x8,y5g7]
  rfl
theorem V4.Data.y5g9 : inspectGroups codes5 5 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr5x9,y5g8]
  rfl

