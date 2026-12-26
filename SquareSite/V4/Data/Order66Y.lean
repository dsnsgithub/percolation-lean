import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags66
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes66 (j : Nat) : Tags := [tag2112,tag2113,tag2114,tag2115,tag2116,tag2117,tag2118,tag2119,tag2120,tag2121,tag2122,tag2123,tag2124,tag2125,tag2126,tag2127,tag2128,tag2129,tag2130,tag2131,tag2132,tag2133,tag2134,tag2135,tag2136,tag2137,tag2138,tag2139,tag2140,tag2141,tag2142,tag2143].getD j zeroTags
#kernel_true V4.Data.yr66x0 : oneGroup codes66 66 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr66x1 : oneGroup codes66 66 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr66x2 : oneGroup codes66 66 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr66x3 : oneGroup codes66 66 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr66x4 : oneGroup codes66 66 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr66x5 : oneGroup codes66 66 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr66x6 : oneGroup codes66 66 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr66x7 : oneGroup codes66 66 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr66x8 : oneGroup codes66 66 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr66x9 : oneGroup codes66 66 5 addresses V4.Data.seq 9
theorem V4.Data.y66g0 : inspectGroups codes66 66 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr66x0,inspectGroups]
  rfl
theorem V4.Data.y66g1 : inspectGroups codes66 66 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr66x1,y66g0]
  rfl
theorem V4.Data.y66g2 : inspectGroups codes66 66 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr66x2,y66g1]
  rfl
theorem V4.Data.y66g3 : inspectGroups codes66 66 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr66x3,y66g2]
  rfl
theorem V4.Data.y66g4 : inspectGroups codes66 66 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr66x4,y66g3]
  rfl
theorem V4.Data.y66g5 : inspectGroups codes66 66 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr66x5,y66g4]
  rfl
theorem V4.Data.y66g6 : inspectGroups codes66 66 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr66x6,y66g5]
  rfl
theorem V4.Data.y66g7 : inspectGroups codes66 66 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr66x7,y66g6]
  rfl
theorem V4.Data.y66g8 : inspectGroups codes66 66 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr66x8,y66g7]
  rfl
theorem V4.Data.y66g9 : inspectGroups codes66 66 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr66x9,y66g8]
  rfl

