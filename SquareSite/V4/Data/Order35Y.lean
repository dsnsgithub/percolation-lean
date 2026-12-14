import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags35
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes35 (j : Nat) : Tags := [tag1120,tag1121,tag1122,tag1123,tag1124,tag1125,tag1126,tag1127,tag1128,tag1129,tag1130,tag1131,tag1132,tag1133,tag1134,tag1135,tag1136,tag1137,tag1138,tag1139,tag1140,tag1141,tag1142,tag1143,tag1144,tag1145,tag1146,tag1147,tag1148,tag1149,tag1150,tag1151].getD j zeroTags
#kernel_true V4.Data.yr35x0 : oneGroup codes35 35 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr35x1 : oneGroup codes35 35 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr35x2 : oneGroup codes35 35 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr35x3 : oneGroup codes35 35 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr35x4 : oneGroup codes35 35 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr35x5 : oneGroup codes35 35 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr35x6 : oneGroup codes35 35 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr35x7 : oneGroup codes35 35 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr35x8 : oneGroup codes35 35 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr35x9 : oneGroup codes35 35 5 addresses V4.Data.seq 9
theorem V4.Data.y35g0 : inspectGroups codes35 35 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr35x0,inspectGroups]
  rfl
theorem V4.Data.y35g1 : inspectGroups codes35 35 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr35x1,y35g0]
  rfl
theorem V4.Data.y35g2 : inspectGroups codes35 35 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr35x2,y35g1]
  rfl
theorem V4.Data.y35g3 : inspectGroups codes35 35 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr35x3,y35g2]
  rfl
theorem V4.Data.y35g4 : inspectGroups codes35 35 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr35x4,y35g3]
  rfl
theorem V4.Data.y35g5 : inspectGroups codes35 35 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr35x5,y35g4]
  rfl
theorem V4.Data.y35g6 : inspectGroups codes35 35 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr35x6,y35g5]
  rfl
theorem V4.Data.y35g7 : inspectGroups codes35 35 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr35x7,y35g6]
  rfl
theorem V4.Data.y35g8 : inspectGroups codes35 35 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr35x8,y35g7]
  rfl
theorem V4.Data.y35g9 : inspectGroups codes35 35 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr35x9,y35g8]
  rfl

