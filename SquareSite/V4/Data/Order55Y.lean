import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags55
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes55 (j : Nat) : Tags := [tag1760,tag1761,tag1762,tag1763,tag1764,tag1765,tag1766,tag1767,tag1768,tag1769,tag1770,tag1771,tag1772,tag1773,tag1774,tag1775,tag1776,tag1777,tag1778,tag1779,tag1780,tag1781,tag1782,tag1783,tag1784,tag1785,tag1786,tag1787,tag1788,tag1789,tag1790,tag1791].getD j zeroTags
#kernel_true V4.Data.yr55x0 : oneGroup codes55 55 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr55x1 : oneGroup codes55 55 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr55x2 : oneGroup codes55 55 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr55x3 : oneGroup codes55 55 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr55x4 : oneGroup codes55 55 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr55x5 : oneGroup codes55 55 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr55x6 : oneGroup codes55 55 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr55x7 : oneGroup codes55 55 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr55x8 : oneGroup codes55 55 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr55x9 : oneGroup codes55 55 5 addresses V4.Data.seq 9
theorem V4.Data.y55g0 : inspectGroups codes55 55 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr55x0,inspectGroups]
  rfl
theorem V4.Data.y55g1 : inspectGroups codes55 55 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr55x1,y55g0]
  rfl
theorem V4.Data.y55g2 : inspectGroups codes55 55 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr55x2,y55g1]
  rfl
theorem V4.Data.y55g3 : inspectGroups codes55 55 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr55x3,y55g2]
  rfl
theorem V4.Data.y55g4 : inspectGroups codes55 55 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr55x4,y55g3]
  rfl
theorem V4.Data.y55g5 : inspectGroups codes55 55 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr55x5,y55g4]
  rfl
theorem V4.Data.y55g6 : inspectGroups codes55 55 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr55x6,y55g5]
  rfl
theorem V4.Data.y55g7 : inspectGroups codes55 55 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr55x7,y55g6]
  rfl
theorem V4.Data.y55g8 : inspectGroups codes55 55 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr55x8,y55g7]
  rfl
theorem V4.Data.y55g9 : inspectGroups codes55 55 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr55x9,y55g8]
  rfl

