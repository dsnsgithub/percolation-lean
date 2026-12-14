import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags43
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes43 (j : Nat) : Tags := [tag1376,tag1377,tag1378,tag1379,tag1380,tag1381,tag1382,tag1383,tag1384,tag1385,tag1386,tag1387,tag1388,tag1389,tag1390,tag1391,tag1392,tag1393,tag1394,tag1395,tag1396,tag1397,tag1398,tag1399,tag1400,tag1401,tag1402,tag1403,tag1404,tag1405,tag1406,tag1407].getD j zeroTags
#kernel_true V4.Data.yr43x0 : oneGroup codes43 43 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr43x1 : oneGroup codes43 43 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr43x2 : oneGroup codes43 43 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr43x3 : oneGroup codes43 43 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr43x4 : oneGroup codes43 43 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr43x5 : oneGroup codes43 43 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr43x6 : oneGroup codes43 43 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr43x7 : oneGroup codes43 43 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr43x8 : oneGroup codes43 43 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr43x9 : oneGroup codes43 43 5 addresses V4.Data.seq 9
theorem V4.Data.y43g0 : inspectGroups codes43 43 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr43x0,inspectGroups]
  rfl
theorem V4.Data.y43g1 : inspectGroups codes43 43 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr43x1,y43g0]
  rfl
theorem V4.Data.y43g2 : inspectGroups codes43 43 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr43x2,y43g1]
  rfl
theorem V4.Data.y43g3 : inspectGroups codes43 43 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr43x3,y43g2]
  rfl
theorem V4.Data.y43g4 : inspectGroups codes43 43 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr43x4,y43g3]
  rfl
theorem V4.Data.y43g5 : inspectGroups codes43 43 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr43x5,y43g4]
  rfl
theorem V4.Data.y43g6 : inspectGroups codes43 43 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr43x6,y43g5]
  rfl
theorem V4.Data.y43g7 : inspectGroups codes43 43 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr43x7,y43g6]
  rfl
theorem V4.Data.y43g8 : inspectGroups codes43 43 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr43x8,y43g7]
  rfl
theorem V4.Data.y43g9 : inspectGroups codes43 43 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr43x9,y43g8]
  rfl

