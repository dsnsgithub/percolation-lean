import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags46
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes46 (j : Nat) : Tags := [tag1472,tag1473,tag1474,tag1475,tag1476,tag1477,tag1478,tag1479,tag1480,tag1481,tag1482,tag1483,tag1484,tag1485,tag1486,tag1487,tag1488,tag1489,tag1490,tag1491,tag1492,tag1493,tag1494,tag1495,tag1496,tag1497,tag1498,tag1499,tag1500,tag1501,tag1502,tag1503].getD j zeroTags
#kernel_true V4.Data.yr46x0 : oneGroup codes46 46 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr46x1 : oneGroup codes46 46 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr46x2 : oneGroup codes46 46 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr46x3 : oneGroup codes46 46 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr46x4 : oneGroup codes46 46 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr46x5 : oneGroup codes46 46 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr46x6 : oneGroup codes46 46 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr46x7 : oneGroup codes46 46 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr46x8 : oneGroup codes46 46 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr46x9 : oneGroup codes46 46 5 addresses V4.Data.seq 9
theorem V4.Data.y46g0 : inspectGroups codes46 46 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr46x0,inspectGroups]
  rfl
theorem V4.Data.y46g1 : inspectGroups codes46 46 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr46x1,y46g0]
  rfl
theorem V4.Data.y46g2 : inspectGroups codes46 46 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr46x2,y46g1]
  rfl
theorem V4.Data.y46g3 : inspectGroups codes46 46 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr46x3,y46g2]
  rfl
theorem V4.Data.y46g4 : inspectGroups codes46 46 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr46x4,y46g3]
  rfl
theorem V4.Data.y46g5 : inspectGroups codes46 46 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr46x5,y46g4]
  rfl
theorem V4.Data.y46g6 : inspectGroups codes46 46 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr46x6,y46g5]
  rfl
theorem V4.Data.y46g7 : inspectGroups codes46 46 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr46x7,y46g6]
  rfl
theorem V4.Data.y46g8 : inspectGroups codes46 46 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr46x8,y46g7]
  rfl
theorem V4.Data.y46g9 : inspectGroups codes46 46 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr46x9,y46g8]
  rfl

