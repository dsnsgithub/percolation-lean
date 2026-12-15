import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags34
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes34 (j : Nat) : Tags := [tag1088,tag1089,tag1090,tag1091,tag1092,tag1093,tag1094,tag1095,tag1096,tag1097,tag1098,tag1099,tag1100,tag1101,tag1102,tag1103,tag1104,tag1105,tag1106,tag1107,tag1108,tag1109,tag1110,tag1111,tag1112,tag1113,tag1114,tag1115,tag1116,tag1117,tag1118,tag1119].getD j zeroTags
#kernel_true V4.Data.yr34x0 : oneGroup codes34 34 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr34x1 : oneGroup codes34 34 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr34x2 : oneGroup codes34 34 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr34x3 : oneGroup codes34 34 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr34x4 : oneGroup codes34 34 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr34x5 : oneGroup codes34 34 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr34x6 : oneGroup codes34 34 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr34x7 : oneGroup codes34 34 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr34x8 : oneGroup codes34 34 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr34x9 : oneGroup codes34 34 5 addresses V4.Data.seq 9
theorem V4.Data.y34g0 : inspectGroups codes34 34 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr34x0,inspectGroups]
  rfl
theorem V4.Data.y34g1 : inspectGroups codes34 34 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr34x1,y34g0]
  rfl
theorem V4.Data.y34g2 : inspectGroups codes34 34 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr34x2,y34g1]
  rfl
theorem V4.Data.y34g3 : inspectGroups codes34 34 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr34x3,y34g2]
  rfl
theorem V4.Data.y34g4 : inspectGroups codes34 34 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr34x4,y34g3]
  rfl
theorem V4.Data.y34g5 : inspectGroups codes34 34 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr34x5,y34g4]
  rfl
theorem V4.Data.y34g6 : inspectGroups codes34 34 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr34x6,y34g5]
  rfl
theorem V4.Data.y34g7 : inspectGroups codes34 34 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr34x7,y34g6]
  rfl
theorem V4.Data.y34g8 : inspectGroups codes34 34 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr34x8,y34g7]
  rfl
theorem V4.Data.y34g9 : inspectGroups codes34 34 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr34x9,y34g8]
  rfl

