import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags49
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes49 (j : Nat) : Tags := [tag1568,tag1569,tag1570,tag1571,tag1572,tag1573,tag1574,tag1575,tag1576,tag1577,tag1578,tag1579,tag1580,tag1581,tag1582,tag1583,tag1584,tag1585,tag1586,tag1587,tag1588,tag1589,tag1590,tag1591,tag1592,tag1593,tag1594,tag1595,tag1596,tag1597,tag1598,tag1599].getD j zeroTags
#kernel_true V4.Data.yr49x0 : oneGroup codes49 49 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr49x1 : oneGroup codes49 49 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr49x2 : oneGroup codes49 49 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr49x3 : oneGroup codes49 49 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr49x4 : oneGroup codes49 49 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr49x5 : oneGroup codes49 49 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr49x6 : oneGroup codes49 49 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr49x7 : oneGroup codes49 49 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr49x8 : oneGroup codes49 49 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr49x9 : oneGroup codes49 49 5 addresses V4.Data.seq 9
theorem V4.Data.y49g0 : inspectGroups codes49 49 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr49x0,inspectGroups]
  rfl
theorem V4.Data.y49g1 : inspectGroups codes49 49 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr49x1,y49g0]
  rfl
theorem V4.Data.y49g2 : inspectGroups codes49 49 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr49x2,y49g1]
  rfl
theorem V4.Data.y49g3 : inspectGroups codes49 49 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr49x3,y49g2]
  rfl
theorem V4.Data.y49g4 : inspectGroups codes49 49 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr49x4,y49g3]
  rfl
theorem V4.Data.y49g5 : inspectGroups codes49 49 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr49x5,y49g4]
  rfl
theorem V4.Data.y49g6 : inspectGroups codes49 49 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr49x6,y49g5]
  rfl
theorem V4.Data.y49g7 : inspectGroups codes49 49 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr49x7,y49g6]
  rfl
theorem V4.Data.y49g8 : inspectGroups codes49 49 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr49x8,y49g7]
  rfl
theorem V4.Data.y49g9 : inspectGroups codes49 49 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr49x9,y49g8]
  rfl

