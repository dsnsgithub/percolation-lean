import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags26
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes26 (j : Nat) : Tags := [tag832,tag833,tag834,tag835,tag836,tag837,tag838,tag839,tag840,tag841,tag842,tag843,tag844,tag845,tag846,tag847,tag848,tag849,tag850,tag851,tag852,tag853,tag854,tag855,tag856,tag857,tag858,tag859,tag860,tag861,tag862,tag863].getD j zeroTags
#kernel_true V4.Data.yr26x0 : oneGroup codes26 26 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr26x1 : oneGroup codes26 26 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr26x2 : oneGroup codes26 26 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr26x3 : oneGroup codes26 26 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr26x4 : oneGroup codes26 26 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr26x5 : oneGroup codes26 26 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr26x6 : oneGroup codes26 26 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr26x7 : oneGroup codes26 26 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr26x8 : oneGroup codes26 26 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr26x9 : oneGroup codes26 26 5 addresses V4.Data.seq 9
theorem V4.Data.y26g0 : inspectGroups codes26 26 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr26x0,inspectGroups]
  rfl
theorem V4.Data.y26g1 : inspectGroups codes26 26 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr26x1,y26g0]
  rfl
theorem V4.Data.y26g2 : inspectGroups codes26 26 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr26x2,y26g1]
  rfl
theorem V4.Data.y26g3 : inspectGroups codes26 26 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr26x3,y26g2]
  rfl
theorem V4.Data.y26g4 : inspectGroups codes26 26 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr26x4,y26g3]
  rfl
theorem V4.Data.y26g5 : inspectGroups codes26 26 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr26x5,y26g4]
  rfl
theorem V4.Data.y26g6 : inspectGroups codes26 26 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr26x6,y26g5]
  rfl
theorem V4.Data.y26g7 : inspectGroups codes26 26 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr26x7,y26g6]
  rfl
theorem V4.Data.y26g8 : inspectGroups codes26 26 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr26x8,y26g7]
  rfl
theorem V4.Data.y26g9 : inspectGroups codes26 26 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr26x9,y26g8]
  rfl

