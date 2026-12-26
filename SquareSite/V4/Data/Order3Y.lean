import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes3 (j : Nat) : Tags := [tag96,tag97,tag98,tag99,tag100,tag101,tag102,tag103,tag104,tag105,tag106,tag107,tag108,tag109,tag110,tag111,tag112,tag113,tag114,tag115,tag116,tag117,tag118,tag119,tag120,tag121,tag122,tag123,tag124,tag125,tag126,tag127].getD j zeroTags
#kernel_true V4.Data.yr3x0 : oneGroup codes3 3 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr3x1 : oneGroup codes3 3 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr3x2 : oneGroup codes3 3 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr3x3 : oneGroup codes3 3 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr3x4 : oneGroup codes3 3 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr3x5 : oneGroup codes3 3 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr3x6 : oneGroup codes3 3 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr3x7 : oneGroup codes3 3 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr3x8 : oneGroup codes3 3 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr3x9 : oneGroup codes3 3 5 addresses V4.Data.seq 9
theorem V4.Data.y3g0 : inspectGroups codes3 3 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr3x0,inspectGroups]
  rfl
theorem V4.Data.y3g1 : inspectGroups codes3 3 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr3x1,y3g0]
  rfl
theorem V4.Data.y3g2 : inspectGroups codes3 3 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr3x2,y3g1]
  rfl
theorem V4.Data.y3g3 : inspectGroups codes3 3 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr3x3,y3g2]
  rfl
theorem V4.Data.y3g4 : inspectGroups codes3 3 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr3x4,y3g3]
  rfl
theorem V4.Data.y3g5 : inspectGroups codes3 3 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr3x5,y3g4]
  rfl
theorem V4.Data.y3g6 : inspectGroups codes3 3 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr3x6,y3g5]
  rfl
theorem V4.Data.y3g7 : inspectGroups codes3 3 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr3x7,y3g6]
  rfl
theorem V4.Data.y3g8 : inspectGroups codes3 3 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr3x8,y3g7]
  rfl
theorem V4.Data.y3g9 : inspectGroups codes3 3 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr3x9,y3g8]
  rfl

