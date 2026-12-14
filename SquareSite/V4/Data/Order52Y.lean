import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags52
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes52 (j : Nat) : Tags := [tag1664,tag1665,tag1666,tag1667,tag1668,tag1669,tag1670,tag1671,tag1672,tag1673,tag1674,tag1675,tag1676,tag1677,tag1678,tag1679,tag1680,tag1681,tag1682,tag1683,tag1684,tag1685,tag1686,tag1687,tag1688,tag1689,tag1690,tag1691,tag1692,tag1693,tag1694,tag1695].getD j zeroTags
#kernel_true V4.Data.yr52x0 : oneGroup codes52 52 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr52x1 : oneGroup codes52 52 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr52x2 : oneGroup codes52 52 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr52x3 : oneGroup codes52 52 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr52x4 : oneGroup codes52 52 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr52x5 : oneGroup codes52 52 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr52x6 : oneGroup codes52 52 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr52x7 : oneGroup codes52 52 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr52x8 : oneGroup codes52 52 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr52x9 : oneGroup codes52 52 5 addresses V4.Data.seq 9
theorem V4.Data.y52g0 : inspectGroups codes52 52 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr52x0,inspectGroups]
  rfl
theorem V4.Data.y52g1 : inspectGroups codes52 52 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr52x1,y52g0]
  rfl
theorem V4.Data.y52g2 : inspectGroups codes52 52 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr52x2,y52g1]
  rfl
theorem V4.Data.y52g3 : inspectGroups codes52 52 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr52x3,y52g2]
  rfl
theorem V4.Data.y52g4 : inspectGroups codes52 52 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr52x4,y52g3]
  rfl
theorem V4.Data.y52g5 : inspectGroups codes52 52 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr52x5,y52g4]
  rfl
theorem V4.Data.y52g6 : inspectGroups codes52 52 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr52x6,y52g5]
  rfl
theorem V4.Data.y52g7 : inspectGroups codes52 52 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr52x7,y52g6]
  rfl
theorem V4.Data.y52g8 : inspectGroups codes52 52 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr52x8,y52g7]
  rfl
theorem V4.Data.y52g9 : inspectGroups codes52 52 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr52x9,y52g8]
  rfl

