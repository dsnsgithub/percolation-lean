import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags37
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes37 (j : Nat) : Tags := [tag1184,tag1185,tag1186,tag1187,tag1188,tag1189,tag1190,tag1191,tag1192,tag1193,tag1194,tag1195,tag1196,tag1197,tag1198,tag1199,tag1200,tag1201,tag1202,tag1203,tag1204,tag1205,tag1206,tag1207,tag1208,tag1209,tag1210,tag1211,tag1212,tag1213,tag1214,tag1215].getD j zeroTags
#kernel_true V4.Data.yr37x0 : oneGroup codes37 37 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr37x1 : oneGroup codes37 37 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr37x2 : oneGroup codes37 37 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr37x3 : oneGroup codes37 37 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr37x4 : oneGroup codes37 37 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr37x5 : oneGroup codes37 37 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr37x6 : oneGroup codes37 37 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr37x7 : oneGroup codes37 37 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr37x8 : oneGroup codes37 37 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr37x9 : oneGroup codes37 37 5 addresses V4.Data.seq 9
theorem V4.Data.y37g0 : inspectGroups codes37 37 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr37x0,inspectGroups]
  rfl
theorem V4.Data.y37g1 : inspectGroups codes37 37 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr37x1,y37g0]
  rfl
theorem V4.Data.y37g2 : inspectGroups codes37 37 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr37x2,y37g1]
  rfl
theorem V4.Data.y37g3 : inspectGroups codes37 37 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr37x3,y37g2]
  rfl
theorem V4.Data.y37g4 : inspectGroups codes37 37 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr37x4,y37g3]
  rfl
theorem V4.Data.y37g5 : inspectGroups codes37 37 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr37x5,y37g4]
  rfl
theorem V4.Data.y37g6 : inspectGroups codes37 37 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr37x6,y37g5]
  rfl
theorem V4.Data.y37g7 : inspectGroups codes37 37 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr37x7,y37g6]
  rfl
theorem V4.Data.y37g8 : inspectGroups codes37 37 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr37x8,y37g7]
  rfl
theorem V4.Data.y37g9 : inspectGroups codes37 37 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr37x9,y37g8]
  rfl

