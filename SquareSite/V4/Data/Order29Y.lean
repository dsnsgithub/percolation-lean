import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags29
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes29 (j : Nat) : Tags := [tag928,tag929,tag930,tag931,tag932,tag933,tag934,tag935,tag936,tag937,tag938,tag939,tag940,tag941,tag942,tag943,tag944,tag945,tag946,tag947,tag948,tag949,tag950,tag951,tag952,tag953,tag954,tag955,tag956,tag957,tag958,tag959].getD j zeroTags
#kernel_true V4.Data.yr29x0 : oneGroup codes29 29 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr29x1 : oneGroup codes29 29 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr29x2 : oneGroup codes29 29 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr29x3 : oneGroup codes29 29 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr29x4 : oneGroup codes29 29 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr29x5 : oneGroup codes29 29 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr29x6 : oneGroup codes29 29 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr29x7 : oneGroup codes29 29 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr29x8 : oneGroup codes29 29 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr29x9 : oneGroup codes29 29 5 addresses V4.Data.seq 9
theorem V4.Data.y29g0 : inspectGroups codes29 29 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr29x0,inspectGroups]
  rfl
theorem V4.Data.y29g1 : inspectGroups codes29 29 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr29x1,y29g0]
  rfl
theorem V4.Data.y29g2 : inspectGroups codes29 29 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr29x2,y29g1]
  rfl
theorem V4.Data.y29g3 : inspectGroups codes29 29 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr29x3,y29g2]
  rfl
theorem V4.Data.y29g4 : inspectGroups codes29 29 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr29x4,y29g3]
  rfl
theorem V4.Data.y29g5 : inspectGroups codes29 29 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr29x5,y29g4]
  rfl
theorem V4.Data.y29g6 : inspectGroups codes29 29 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr29x6,y29g5]
  rfl
theorem V4.Data.y29g7 : inspectGroups codes29 29 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr29x7,y29g6]
  rfl
theorem V4.Data.y29g8 : inspectGroups codes29 29 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr29x8,y29g7]
  rfl
theorem V4.Data.y29g9 : inspectGroups codes29 29 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr29x9,y29g8]
  rfl

