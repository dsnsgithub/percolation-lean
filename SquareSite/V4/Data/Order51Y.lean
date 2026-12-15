import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags51
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes51 (j : Nat) : Tags := [tag1632,tag1633,tag1634,tag1635,tag1636,tag1637,tag1638,tag1639,tag1640,tag1641,tag1642,tag1643,tag1644,tag1645,tag1646,tag1647,tag1648,tag1649,tag1650,tag1651,tag1652,tag1653,tag1654,tag1655,tag1656,tag1657,tag1658,tag1659,tag1660,tag1661,tag1662,tag1663].getD j zeroTags
#kernel_true V4.Data.yr51x0 : oneGroup codes51 51 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr51x1 : oneGroup codes51 51 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr51x2 : oneGroup codes51 51 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr51x3 : oneGroup codes51 51 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr51x4 : oneGroup codes51 51 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr51x5 : oneGroup codes51 51 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr51x6 : oneGroup codes51 51 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr51x7 : oneGroup codes51 51 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr51x8 : oneGroup codes51 51 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr51x9 : oneGroup codes51 51 5 addresses V4.Data.seq 9
theorem V4.Data.y51g0 : inspectGroups codes51 51 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr51x0,inspectGroups]
  rfl
theorem V4.Data.y51g1 : inspectGroups codes51 51 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr51x1,y51g0]
  rfl
theorem V4.Data.y51g2 : inspectGroups codes51 51 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr51x2,y51g1]
  rfl
theorem V4.Data.y51g3 : inspectGroups codes51 51 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr51x3,y51g2]
  rfl
theorem V4.Data.y51g4 : inspectGroups codes51 51 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr51x4,y51g3]
  rfl
theorem V4.Data.y51g5 : inspectGroups codes51 51 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr51x5,y51g4]
  rfl
theorem V4.Data.y51g6 : inspectGroups codes51 51 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr51x6,y51g5]
  rfl
theorem V4.Data.y51g7 : inspectGroups codes51 51 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr51x7,y51g6]
  rfl
theorem V4.Data.y51g8 : inspectGroups codes51 51 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr51x8,y51g7]
  rfl
theorem V4.Data.y51g9 : inspectGroups codes51 51 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr51x9,y51g8]
  rfl

