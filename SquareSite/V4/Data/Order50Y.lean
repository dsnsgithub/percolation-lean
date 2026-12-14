import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags50
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes50 (j : Nat) : Tags := [tag1600,tag1601,tag1602,tag1603,tag1604,tag1605,tag1606,tag1607,tag1608,tag1609,tag1610,tag1611,tag1612,tag1613,tag1614,tag1615,tag1616,tag1617,tag1618,tag1619,tag1620,tag1621,tag1622,tag1623,tag1624,tag1625,tag1626,tag1627,tag1628,tag1629,tag1630,tag1631].getD j zeroTags
#kernel_true V4.Data.yr50x0 : oneGroup codes50 50 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr50x1 : oneGroup codes50 50 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr50x2 : oneGroup codes50 50 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr50x3 : oneGroup codes50 50 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr50x4 : oneGroup codes50 50 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr50x5 : oneGroup codes50 50 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr50x6 : oneGroup codes50 50 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr50x7 : oneGroup codes50 50 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr50x8 : oneGroup codes50 50 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr50x9 : oneGroup codes50 50 5 addresses V4.Data.seq 9
theorem V4.Data.y50g0 : inspectGroups codes50 50 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr50x0,inspectGroups]
  rfl
theorem V4.Data.y50g1 : inspectGroups codes50 50 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr50x1,y50g0]
  rfl
theorem V4.Data.y50g2 : inspectGroups codes50 50 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr50x2,y50g1]
  rfl
theorem V4.Data.y50g3 : inspectGroups codes50 50 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr50x3,y50g2]
  rfl
theorem V4.Data.y50g4 : inspectGroups codes50 50 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr50x4,y50g3]
  rfl
theorem V4.Data.y50g5 : inspectGroups codes50 50 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr50x5,y50g4]
  rfl
theorem V4.Data.y50g6 : inspectGroups codes50 50 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr50x6,y50g5]
  rfl
theorem V4.Data.y50g7 : inspectGroups codes50 50 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr50x7,y50g6]
  rfl
theorem V4.Data.y50g8 : inspectGroups codes50 50 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr50x8,y50g7]
  rfl
theorem V4.Data.y50g9 : inspectGroups codes50 50 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr50x9,y50g8]
  rfl

