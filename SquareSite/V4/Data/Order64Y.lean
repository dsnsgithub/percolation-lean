import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags64
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes64 (j : Nat) : Tags := [tag2048,tag2049,tag2050,tag2051,tag2052,tag2053,tag2054,tag2055,tag2056,tag2057,tag2058,tag2059,tag2060,tag2061,tag2062,tag2063,tag2064,tag2065,tag2066,tag2067,tag2068,tag2069,tag2070,tag2071,tag2072,tag2073,tag2074,tag2075,tag2076,tag2077,tag2078,tag2079].getD j zeroTags
#kernel_true V4.Data.yr64x0 : oneGroup codes64 64 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr64x1 : oneGroup codes64 64 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr64x2 : oneGroup codes64 64 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr64x3 : oneGroup codes64 64 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr64x4 : oneGroup codes64 64 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr64x5 : oneGroup codes64 64 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr64x6 : oneGroup codes64 64 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr64x7 : oneGroup codes64 64 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr64x8 : oneGroup codes64 64 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr64x9 : oneGroup codes64 64 5 addresses V4.Data.seq 9
theorem V4.Data.y64g0 : inspectGroups codes64 64 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr64x0,inspectGroups]
  rfl
theorem V4.Data.y64g1 : inspectGroups codes64 64 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr64x1,y64g0]
  rfl
theorem V4.Data.y64g2 : inspectGroups codes64 64 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr64x2,y64g1]
  rfl
theorem V4.Data.y64g3 : inspectGroups codes64 64 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr64x3,y64g2]
  rfl
theorem V4.Data.y64g4 : inspectGroups codes64 64 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr64x4,y64g3]
  rfl
theorem V4.Data.y64g5 : inspectGroups codes64 64 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr64x5,y64g4]
  rfl
theorem V4.Data.y64g6 : inspectGroups codes64 64 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr64x6,y64g5]
  rfl
theorem V4.Data.y64g7 : inspectGroups codes64 64 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr64x7,y64g6]
  rfl
theorem V4.Data.y64g8 : inspectGroups codes64 64 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr64x8,y64g7]
  rfl
theorem V4.Data.y64g9 : inspectGroups codes64 64 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr64x9,y64g8]
  rfl

