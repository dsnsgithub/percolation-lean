import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags39
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes39 (j : Nat) : Tags := [tag1248,tag1249,tag1250,tag1251,tag1252,tag1253,tag1254,tag1255,tag1256,tag1257,tag1258,tag1259,tag1260,tag1261,tag1262,tag1263,tag1264,tag1265,tag1266,tag1267,tag1268,tag1269,tag1270,tag1271,tag1272,tag1273,tag1274,tag1275,tag1276,tag1277,tag1278,tag1279].getD j zeroTags
#kernel_true V4.Data.yr39x0 : oneGroup codes39 39 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr39x1 : oneGroup codes39 39 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr39x2 : oneGroup codes39 39 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr39x3 : oneGroup codes39 39 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr39x4 : oneGroup codes39 39 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr39x5 : oneGroup codes39 39 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr39x6 : oneGroup codes39 39 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr39x7 : oneGroup codes39 39 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr39x8 : oneGroup codes39 39 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr39x9 : oneGroup codes39 39 5 addresses V4.Data.seq 9
theorem V4.Data.y39g0 : inspectGroups codes39 39 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr39x0,inspectGroups]
  rfl
theorem V4.Data.y39g1 : inspectGroups codes39 39 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr39x1,y39g0]
  rfl
theorem V4.Data.y39g2 : inspectGroups codes39 39 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr39x2,y39g1]
  rfl
theorem V4.Data.y39g3 : inspectGroups codes39 39 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr39x3,y39g2]
  rfl
theorem V4.Data.y39g4 : inspectGroups codes39 39 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr39x4,y39g3]
  rfl
theorem V4.Data.y39g5 : inspectGroups codes39 39 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr39x5,y39g4]
  rfl
theorem V4.Data.y39g6 : inspectGroups codes39 39 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr39x6,y39g5]
  rfl
theorem V4.Data.y39g7 : inspectGroups codes39 39 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr39x7,y39g6]
  rfl
theorem V4.Data.y39g8 : inspectGroups codes39 39 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr39x8,y39g7]
  rfl
theorem V4.Data.y39g9 : inspectGroups codes39 39 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr39x9,y39g8]
  rfl

