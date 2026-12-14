import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags45
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes45 (j : Nat) : Tags := [tag1440,tag1441,tag1442,tag1443,tag1444,tag1445,tag1446,tag1447,tag1448,tag1449,tag1450,tag1451,tag1452,tag1453,tag1454,tag1455,tag1456,tag1457,tag1458,tag1459,tag1460,tag1461,tag1462,tag1463,tag1464,tag1465,tag1466,tag1467,tag1468,tag1469,tag1470,tag1471].getD j zeroTags
#kernel_true V4.Data.yr45x0 : oneGroup codes45 45 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr45x1 : oneGroup codes45 45 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr45x2 : oneGroup codes45 45 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr45x3 : oneGroup codes45 45 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr45x4 : oneGroup codes45 45 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr45x5 : oneGroup codes45 45 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr45x6 : oneGroup codes45 45 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr45x7 : oneGroup codes45 45 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr45x8 : oneGroup codes45 45 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr45x9 : oneGroup codes45 45 5 addresses V4.Data.seq 9
theorem V4.Data.y45g0 : inspectGroups codes45 45 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr45x0,inspectGroups]
  rfl
theorem V4.Data.y45g1 : inspectGroups codes45 45 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr45x1,y45g0]
  rfl
theorem V4.Data.y45g2 : inspectGroups codes45 45 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr45x2,y45g1]
  rfl
theorem V4.Data.y45g3 : inspectGroups codes45 45 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr45x3,y45g2]
  rfl
theorem V4.Data.y45g4 : inspectGroups codes45 45 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr45x4,y45g3]
  rfl
theorem V4.Data.y45g5 : inspectGroups codes45 45 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr45x5,y45g4]
  rfl
theorem V4.Data.y45g6 : inspectGroups codes45 45 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr45x6,y45g5]
  rfl
theorem V4.Data.y45g7 : inspectGroups codes45 45 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr45x7,y45g6]
  rfl
theorem V4.Data.y45g8 : inspectGroups codes45 45 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr45x8,y45g7]
  rfl
theorem V4.Data.y45g9 : inspectGroups codes45 45 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr45x9,y45g8]
  rfl

