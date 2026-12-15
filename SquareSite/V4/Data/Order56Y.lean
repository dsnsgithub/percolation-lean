import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags56
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes56 (j : Nat) : Tags := [tag1792,tag1793,tag1794,tag1795,tag1796,tag1797,tag1798,tag1799,tag1800,tag1801,tag1802,tag1803,tag1804,tag1805,tag1806,tag1807,tag1808,tag1809,tag1810,tag1811,tag1812,tag1813,tag1814,tag1815,tag1816,tag1817,tag1818,tag1819,tag1820,tag1821,tag1822,tag1823].getD j zeroTags
#kernel_true V4.Data.yr56x0 : oneGroup codes56 56 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr56x1 : oneGroup codes56 56 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr56x2 : oneGroup codes56 56 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr56x3 : oneGroup codes56 56 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr56x4 : oneGroup codes56 56 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr56x5 : oneGroup codes56 56 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr56x6 : oneGroup codes56 56 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr56x7 : oneGroup codes56 56 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr56x8 : oneGroup codes56 56 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr56x9 : oneGroup codes56 56 5 addresses V4.Data.seq 9
theorem V4.Data.y56g0 : inspectGroups codes56 56 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr56x0,inspectGroups]
  rfl
theorem V4.Data.y56g1 : inspectGroups codes56 56 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr56x1,y56g0]
  rfl
theorem V4.Data.y56g2 : inspectGroups codes56 56 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr56x2,y56g1]
  rfl
theorem V4.Data.y56g3 : inspectGroups codes56 56 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr56x3,y56g2]
  rfl
theorem V4.Data.y56g4 : inspectGroups codes56 56 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr56x4,y56g3]
  rfl
theorem V4.Data.y56g5 : inspectGroups codes56 56 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr56x5,y56g4]
  rfl
theorem V4.Data.y56g6 : inspectGroups codes56 56 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr56x6,y56g5]
  rfl
theorem V4.Data.y56g7 : inspectGroups codes56 56 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr56x7,y56g6]
  rfl
theorem V4.Data.y56g8 : inspectGroups codes56 56 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr56x8,y56g7]
  rfl
theorem V4.Data.y56g9 : inspectGroups codes56 56 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr56x9,y56g8]
  rfl

