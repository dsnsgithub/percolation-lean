import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags47
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes47 (j : Nat) : Tags := [tag1504,tag1505,tag1506,tag1507,tag1508,tag1509,tag1510,tag1511,tag1512,tag1513,tag1514,tag1515,tag1516,tag1517,tag1518,tag1519,tag1520,tag1521,tag1522,tag1523,tag1524,tag1525,tag1526,tag1527,tag1528,tag1529,tag1530,tag1531,tag1532,tag1533,tag1534,tag1535].getD j zeroTags
#kernel_true V4.Data.yr47x0 : oneGroup codes47 47 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr47x1 : oneGroup codes47 47 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr47x2 : oneGroup codes47 47 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr47x3 : oneGroup codes47 47 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr47x4 : oneGroup codes47 47 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr47x5 : oneGroup codes47 47 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr47x6 : oneGroup codes47 47 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr47x7 : oneGroup codes47 47 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr47x8 : oneGroup codes47 47 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr47x9 : oneGroup codes47 47 5 addresses V4.Data.seq 9
theorem V4.Data.y47g0 : inspectGroups codes47 47 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr47x0,inspectGroups]
  rfl
theorem V4.Data.y47g1 : inspectGroups codes47 47 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr47x1,y47g0]
  rfl
theorem V4.Data.y47g2 : inspectGroups codes47 47 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr47x2,y47g1]
  rfl
theorem V4.Data.y47g3 : inspectGroups codes47 47 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr47x3,y47g2]
  rfl
theorem V4.Data.y47g4 : inspectGroups codes47 47 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr47x4,y47g3]
  rfl
theorem V4.Data.y47g5 : inspectGroups codes47 47 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr47x5,y47g4]
  rfl
theorem V4.Data.y47g6 : inspectGroups codes47 47 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr47x6,y47g5]
  rfl
theorem V4.Data.y47g7 : inspectGroups codes47 47 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr47x7,y47g6]
  rfl
theorem V4.Data.y47g8 : inspectGroups codes47 47 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr47x8,y47g7]
  rfl
theorem V4.Data.y47g9 : inspectGroups codes47 47 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr47x9,y47g8]
  rfl

