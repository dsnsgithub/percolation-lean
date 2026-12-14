import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags40
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes40 (j : Nat) : Tags := [tag1280,tag1281,tag1282,tag1283,tag1284,tag1285,tag1286,tag1287,tag1288,tag1289,tag1290,tag1291,tag1292,tag1293,tag1294,tag1295,tag1296,tag1297,tag1298,tag1299,tag1300,tag1301,tag1302,tag1303,tag1304,tag1305,tag1306,tag1307,tag1308,tag1309,tag1310,tag1311].getD j zeroTags
#kernel_true V4.Data.yr40x0 : oneGroup codes40 40 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr40x1 : oneGroup codes40 40 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr40x2 : oneGroup codes40 40 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr40x3 : oneGroup codes40 40 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr40x4 : oneGroup codes40 40 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr40x5 : oneGroup codes40 40 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr40x6 : oneGroup codes40 40 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr40x7 : oneGroup codes40 40 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr40x8 : oneGroup codes40 40 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr40x9 : oneGroup codes40 40 5 addresses V4.Data.seq 9
theorem V4.Data.y40g0 : inspectGroups codes40 40 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr40x0,inspectGroups]
  rfl
theorem V4.Data.y40g1 : inspectGroups codes40 40 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr40x1,y40g0]
  rfl
theorem V4.Data.y40g2 : inspectGroups codes40 40 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr40x2,y40g1]
  rfl
theorem V4.Data.y40g3 : inspectGroups codes40 40 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr40x3,y40g2]
  rfl
theorem V4.Data.y40g4 : inspectGroups codes40 40 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr40x4,y40g3]
  rfl
theorem V4.Data.y40g5 : inspectGroups codes40 40 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr40x5,y40g4]
  rfl
theorem V4.Data.y40g6 : inspectGroups codes40 40 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr40x6,y40g5]
  rfl
theorem V4.Data.y40g7 : inspectGroups codes40 40 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr40x7,y40g6]
  rfl
theorem V4.Data.y40g8 : inspectGroups codes40 40 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr40x8,y40g7]
  rfl
theorem V4.Data.y40g9 : inspectGroups codes40 40 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr40x9,y40g8]
  rfl

