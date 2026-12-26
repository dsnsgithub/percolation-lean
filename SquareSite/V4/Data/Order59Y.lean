import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags59
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes59 (j : Nat) : Tags := [tag1888,tag1889,tag1890,tag1891,tag1892,tag1893,tag1894,tag1895,tag1896,tag1897,tag1898,tag1899,tag1900,tag1901,tag1902,tag1903,tag1904,tag1905,tag1906,tag1907,tag1908,tag1909,tag1910,tag1911,tag1912,tag1913,tag1914,tag1915,tag1916,tag1917,tag1918,tag1919].getD j zeroTags
#kernel_true V4.Data.yr59x0 : oneGroup codes59 59 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr59x1 : oneGroup codes59 59 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr59x2 : oneGroup codes59 59 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr59x3 : oneGroup codes59 59 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr59x4 : oneGroup codes59 59 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr59x5 : oneGroup codes59 59 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr59x6 : oneGroup codes59 59 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr59x7 : oneGroup codes59 59 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr59x8 : oneGroup codes59 59 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr59x9 : oneGroup codes59 59 5 addresses V4.Data.seq 9
theorem V4.Data.y59g0 : inspectGroups codes59 59 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr59x0,inspectGroups]
  rfl
theorem V4.Data.y59g1 : inspectGroups codes59 59 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr59x1,y59g0]
  rfl
theorem V4.Data.y59g2 : inspectGroups codes59 59 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr59x2,y59g1]
  rfl
theorem V4.Data.y59g3 : inspectGroups codes59 59 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr59x3,y59g2]
  rfl
theorem V4.Data.y59g4 : inspectGroups codes59 59 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr59x4,y59g3]
  rfl
theorem V4.Data.y59g5 : inspectGroups codes59 59 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr59x5,y59g4]
  rfl
theorem V4.Data.y59g6 : inspectGroups codes59 59 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr59x6,y59g5]
  rfl
theorem V4.Data.y59g7 : inspectGroups codes59 59 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr59x7,y59g6]
  rfl
theorem V4.Data.y59g8 : inspectGroups codes59 59 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr59x8,y59g7]
  rfl
theorem V4.Data.y59g9 : inspectGroups codes59 59 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr59x9,y59g8]
  rfl

