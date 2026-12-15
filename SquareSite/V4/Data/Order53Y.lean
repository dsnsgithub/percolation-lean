import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags53
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes53 (j : Nat) : Tags := [tag1696,tag1697,tag1698,tag1699,tag1700,tag1701,tag1702,tag1703,tag1704,tag1705,tag1706,tag1707,tag1708,tag1709,tag1710,tag1711,tag1712,tag1713,tag1714,tag1715,tag1716,tag1717,tag1718,tag1719,tag1720,tag1721,tag1722,tag1723,tag1724,tag1725,tag1726,tag1727].getD j zeroTags
#kernel_true V4.Data.yr53x0 : oneGroup codes53 53 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr53x1 : oneGroup codes53 53 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr53x2 : oneGroup codes53 53 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr53x3 : oneGroup codes53 53 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr53x4 : oneGroup codes53 53 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr53x5 : oneGroup codes53 53 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr53x6 : oneGroup codes53 53 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr53x7 : oneGroup codes53 53 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr53x8 : oneGroup codes53 53 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr53x9 : oneGroup codes53 53 5 addresses V4.Data.seq 9
theorem V4.Data.y53g0 : inspectGroups codes53 53 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr53x0,inspectGroups]
  rfl
theorem V4.Data.y53g1 : inspectGroups codes53 53 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr53x1,y53g0]
  rfl
theorem V4.Data.y53g2 : inspectGroups codes53 53 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr53x2,y53g1]
  rfl
theorem V4.Data.y53g3 : inspectGroups codes53 53 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr53x3,y53g2]
  rfl
theorem V4.Data.y53g4 : inspectGroups codes53 53 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr53x4,y53g3]
  rfl
theorem V4.Data.y53g5 : inspectGroups codes53 53 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr53x5,y53g4]
  rfl
theorem V4.Data.y53g6 : inspectGroups codes53 53 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr53x6,y53g5]
  rfl
theorem V4.Data.y53g7 : inspectGroups codes53 53 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr53x7,y53g6]
  rfl
theorem V4.Data.y53g8 : inspectGroups codes53 53 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr53x8,y53g7]
  rfl
theorem V4.Data.y53g9 : inspectGroups codes53 53 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr53x9,y53g8]
  rfl

