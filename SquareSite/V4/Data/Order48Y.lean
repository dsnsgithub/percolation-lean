import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags48
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes48 (j : Nat) : Tags := [tag1536,tag1537,tag1538,tag1539,tag1540,tag1541,tag1542,tag1543,tag1544,tag1545,tag1546,tag1547,tag1548,tag1549,tag1550,tag1551,tag1552,tag1553,tag1554,tag1555,tag1556,tag1557,tag1558,tag1559,tag1560,tag1561,tag1562,tag1563,tag1564,tag1565,tag1566,tag1567].getD j zeroTags
#kernel_true V4.Data.yr48x0 : oneGroup codes48 48 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr48x1 : oneGroup codes48 48 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr48x2 : oneGroup codes48 48 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr48x3 : oneGroup codes48 48 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr48x4 : oneGroup codes48 48 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr48x5 : oneGroup codes48 48 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr48x6 : oneGroup codes48 48 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr48x7 : oneGroup codes48 48 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr48x8 : oneGroup codes48 48 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr48x9 : oneGroup codes48 48 5 addresses V4.Data.seq 9
theorem V4.Data.y48g0 : inspectGroups codes48 48 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr48x0,inspectGroups]
  rfl
theorem V4.Data.y48g1 : inspectGroups codes48 48 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr48x1,y48g0]
  rfl
theorem V4.Data.y48g2 : inspectGroups codes48 48 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr48x2,y48g1]
  rfl
theorem V4.Data.y48g3 : inspectGroups codes48 48 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr48x3,y48g2]
  rfl
theorem V4.Data.y48g4 : inspectGroups codes48 48 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr48x4,y48g3]
  rfl
theorem V4.Data.y48g5 : inspectGroups codes48 48 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr48x5,y48g4]
  rfl
theorem V4.Data.y48g6 : inspectGroups codes48 48 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr48x6,y48g5]
  rfl
theorem V4.Data.y48g7 : inspectGroups codes48 48 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr48x7,y48g6]
  rfl
theorem V4.Data.y48g8 : inspectGroups codes48 48 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr48x8,y48g7]
  rfl
theorem V4.Data.y48g9 : inspectGroups codes48 48 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr48x9,y48g8]
  rfl

