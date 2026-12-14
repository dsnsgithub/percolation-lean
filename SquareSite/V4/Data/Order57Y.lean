import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags57
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes57 (j : Nat) : Tags := [tag1824,tag1825,tag1826,tag1827,tag1828,tag1829,tag1830,tag1831,tag1832,tag1833,tag1834,tag1835,tag1836,tag1837,tag1838,tag1839,tag1840,tag1841,tag1842,tag1843,tag1844,tag1845,tag1846,tag1847,tag1848,tag1849,tag1850,tag1851,tag1852,tag1853,tag1854,tag1855].getD j zeroTags
#kernel_true V4.Data.yr57x0 : oneGroup codes57 57 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr57x1 : oneGroup codes57 57 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr57x2 : oneGroup codes57 57 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr57x3 : oneGroup codes57 57 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr57x4 : oneGroup codes57 57 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr57x5 : oneGroup codes57 57 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr57x6 : oneGroup codes57 57 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr57x7 : oneGroup codes57 57 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr57x8 : oneGroup codes57 57 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr57x9 : oneGroup codes57 57 5 addresses V4.Data.seq 9
theorem V4.Data.y57g0 : inspectGroups codes57 57 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr57x0,inspectGroups]
  rfl
theorem V4.Data.y57g1 : inspectGroups codes57 57 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr57x1,y57g0]
  rfl
theorem V4.Data.y57g2 : inspectGroups codes57 57 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr57x2,y57g1]
  rfl
theorem V4.Data.y57g3 : inspectGroups codes57 57 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr57x3,y57g2]
  rfl
theorem V4.Data.y57g4 : inspectGroups codes57 57 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr57x4,y57g3]
  rfl
theorem V4.Data.y57g5 : inspectGroups codes57 57 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr57x5,y57g4]
  rfl
theorem V4.Data.y57g6 : inspectGroups codes57 57 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr57x6,y57g5]
  rfl
theorem V4.Data.y57g7 : inspectGroups codes57 57 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr57x7,y57g6]
  rfl
theorem V4.Data.y57g8 : inspectGroups codes57 57 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr57x8,y57g7]
  rfl
theorem V4.Data.y57g9 : inspectGroups codes57 57 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr57x9,y57g8]
  rfl

