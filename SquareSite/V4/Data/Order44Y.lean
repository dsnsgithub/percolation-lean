import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags44
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes44 (j : Nat) : Tags := [tag1408,tag1409,tag1410,tag1411,tag1412,tag1413,tag1414,tag1415,tag1416,tag1417,tag1418,tag1419,tag1420,tag1421,tag1422,tag1423,tag1424,tag1425,tag1426,tag1427,tag1428,tag1429,tag1430,tag1431,tag1432,tag1433,tag1434,tag1435,tag1436,tag1437,tag1438,tag1439].getD j zeroTags
#kernel_true V4.Data.yr44x0 : oneGroup codes44 44 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr44x1 : oneGroup codes44 44 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr44x2 : oneGroup codes44 44 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr44x3 : oneGroup codes44 44 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr44x4 : oneGroup codes44 44 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr44x5 : oneGroup codes44 44 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr44x6 : oneGroup codes44 44 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr44x7 : oneGroup codes44 44 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr44x8 : oneGroup codes44 44 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr44x9 : oneGroup codes44 44 5 addresses V4.Data.seq 9
theorem V4.Data.y44g0 : inspectGroups codes44 44 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr44x0,inspectGroups]
  rfl
theorem V4.Data.y44g1 : inspectGroups codes44 44 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr44x1,y44g0]
  rfl
theorem V4.Data.y44g2 : inspectGroups codes44 44 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr44x2,y44g1]
  rfl
theorem V4.Data.y44g3 : inspectGroups codes44 44 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr44x3,y44g2]
  rfl
theorem V4.Data.y44g4 : inspectGroups codes44 44 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr44x4,y44g3]
  rfl
theorem V4.Data.y44g5 : inspectGroups codes44 44 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr44x5,y44g4]
  rfl
theorem V4.Data.y44g6 : inspectGroups codes44 44 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr44x6,y44g5]
  rfl
theorem V4.Data.y44g7 : inspectGroups codes44 44 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr44x7,y44g6]
  rfl
theorem V4.Data.y44g8 : inspectGroups codes44 44 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr44x8,y44g7]
  rfl
theorem V4.Data.y44g9 : inspectGroups codes44 44 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr44x9,y44g8]
  rfl

