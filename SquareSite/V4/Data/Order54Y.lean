import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags54
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes54 (j : Nat) : Tags := [tag1728,tag1729,tag1730,tag1731,tag1732,tag1733,tag1734,tag1735,tag1736,tag1737,tag1738,tag1739,tag1740,tag1741,tag1742,tag1743,tag1744,tag1745,tag1746,tag1747,tag1748,tag1749,tag1750,tag1751,tag1752,tag1753,tag1754,tag1755,tag1756,tag1757,tag1758,tag1759].getD j zeroTags
#kernel_true V4.Data.yr54x0 : oneGroup codes54 54 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr54x1 : oneGroup codes54 54 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr54x2 : oneGroup codes54 54 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr54x3 : oneGroup codes54 54 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr54x4 : oneGroup codes54 54 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr54x5 : oneGroup codes54 54 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr54x6 : oneGroup codes54 54 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr54x7 : oneGroup codes54 54 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr54x8 : oneGroup codes54 54 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr54x9 : oneGroup codes54 54 5 addresses V4.Data.seq 9
theorem V4.Data.y54g0 : inspectGroups codes54 54 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr54x0,inspectGroups]
  rfl
theorem V4.Data.y54g1 : inspectGroups codes54 54 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr54x1,y54g0]
  rfl
theorem V4.Data.y54g2 : inspectGroups codes54 54 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr54x2,y54g1]
  rfl
theorem V4.Data.y54g3 : inspectGroups codes54 54 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr54x3,y54g2]
  rfl
theorem V4.Data.y54g4 : inspectGroups codes54 54 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr54x4,y54g3]
  rfl
theorem V4.Data.y54g5 : inspectGroups codes54 54 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr54x5,y54g4]
  rfl
theorem V4.Data.y54g6 : inspectGroups codes54 54 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr54x6,y54g5]
  rfl
theorem V4.Data.y54g7 : inspectGroups codes54 54 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr54x7,y54g6]
  rfl
theorem V4.Data.y54g8 : inspectGroups codes54 54 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr54x8,y54g7]
  rfl
theorem V4.Data.y54g9 : inspectGroups codes54 54 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr54x9,y54g8]
  rfl

