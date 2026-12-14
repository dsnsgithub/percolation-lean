import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags36
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes36 (j : Nat) : Tags := [tag1152,tag1153,tag1154,tag1155,tag1156,tag1157,tag1158,tag1159,tag1160,tag1161,tag1162,tag1163,tag1164,tag1165,tag1166,tag1167,tag1168,tag1169,tag1170,tag1171,tag1172,tag1173,tag1174,tag1175,tag1176,tag1177,tag1178,tag1179,tag1180,tag1181,tag1182,tag1183].getD j zeroTags
#kernel_true V4.Data.yr36x0 : oneGroup codes36 36 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr36x1 : oneGroup codes36 36 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr36x2 : oneGroup codes36 36 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr36x3 : oneGroup codes36 36 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr36x4 : oneGroup codes36 36 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr36x5 : oneGroup codes36 36 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr36x6 : oneGroup codes36 36 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr36x7 : oneGroup codes36 36 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr36x8 : oneGroup codes36 36 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr36x9 : oneGroup codes36 36 5 addresses V4.Data.seq 9
theorem V4.Data.y36g0 : inspectGroups codes36 36 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr36x0,inspectGroups]
  rfl
theorem V4.Data.y36g1 : inspectGroups codes36 36 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr36x1,y36g0]
  rfl
theorem V4.Data.y36g2 : inspectGroups codes36 36 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr36x2,y36g1]
  rfl
theorem V4.Data.y36g3 : inspectGroups codes36 36 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr36x3,y36g2]
  rfl
theorem V4.Data.y36g4 : inspectGroups codes36 36 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr36x4,y36g3]
  rfl
theorem V4.Data.y36g5 : inspectGroups codes36 36 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr36x5,y36g4]
  rfl
theorem V4.Data.y36g6 : inspectGroups codes36 36 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr36x6,y36g5]
  rfl
theorem V4.Data.y36g7 : inspectGroups codes36 36 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr36x7,y36g6]
  rfl
theorem V4.Data.y36g8 : inspectGroups codes36 36 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr36x8,y36g7]
  rfl
theorem V4.Data.y36g9 : inspectGroups codes36 36 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr36x9,y36g8]
  rfl

