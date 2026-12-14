import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags42
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes42 (j : Nat) : Tags := [tag1344,tag1345,tag1346,tag1347,tag1348,tag1349,tag1350,tag1351,tag1352,tag1353,tag1354,tag1355,tag1356,tag1357,tag1358,tag1359,tag1360,tag1361,tag1362,tag1363,tag1364,tag1365,tag1366,tag1367,tag1368,tag1369,tag1370,tag1371,tag1372,tag1373,tag1374,tag1375].getD j zeroTags
#kernel_true V4.Data.yr42x0 : oneGroup codes42 42 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr42x1 : oneGroup codes42 42 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr42x2 : oneGroup codes42 42 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr42x3 : oneGroup codes42 42 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr42x4 : oneGroup codes42 42 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr42x5 : oneGroup codes42 42 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr42x6 : oneGroup codes42 42 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr42x7 : oneGroup codes42 42 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr42x8 : oneGroup codes42 42 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr42x9 : oneGroup codes42 42 5 addresses V4.Data.seq 9
theorem V4.Data.y42g0 : inspectGroups codes42 42 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr42x0,inspectGroups]
  rfl
theorem V4.Data.y42g1 : inspectGroups codes42 42 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr42x1,y42g0]
  rfl
theorem V4.Data.y42g2 : inspectGroups codes42 42 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr42x2,y42g1]
  rfl
theorem V4.Data.y42g3 : inspectGroups codes42 42 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr42x3,y42g2]
  rfl
theorem V4.Data.y42g4 : inspectGroups codes42 42 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr42x4,y42g3]
  rfl
theorem V4.Data.y42g5 : inspectGroups codes42 42 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr42x5,y42g4]
  rfl
theorem V4.Data.y42g6 : inspectGroups codes42 42 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr42x6,y42g5]
  rfl
theorem V4.Data.y42g7 : inspectGroups codes42 42 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr42x7,y42g6]
  rfl
theorem V4.Data.y42g8 : inspectGroups codes42 42 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr42x8,y42g7]
  rfl
theorem V4.Data.y42g9 : inspectGroups codes42 42 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr42x9,y42g8]
  rfl

