import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags78
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes78 (j : Nat) : Tags := [tag2496,tag2497,tag2498,tag2499,tag2500,tag2501,tag2502,tag2503,tag2504,tag2505,tag2506,tag2507,tag2508,tag2509,tag2510,tag2511,tag2512,tag2513,tag2514,tag2515,tag2516,tag2517,tag2518,tag2519,tag2520,tag2521,tag2522,tag2523,tag2524,tag2525,tag2526,tag2527].getD j zeroTags
#kernel_true V4.Data.yr78x0 : oneGroup codes78 78 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr78x1 : oneGroup codes78 78 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr78x2 : oneGroup codes78 78 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr78x3 : oneGroup codes78 78 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr78x4 : oneGroup codes78 78 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr78x5 : oneGroup codes78 78 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr78x6 : oneGroup codes78 78 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr78x7 : oneGroup codes78 78 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr78x8 : oneGroup codes78 78 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr78x9 : oneGroup codes78 78 5 addresses V4.Data.seq 9
theorem V4.Data.y78g0 : inspectGroups codes78 78 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr78x0,inspectGroups]
  rfl
theorem V4.Data.y78g1 : inspectGroups codes78 78 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr78x1,y78g0]
  rfl
theorem V4.Data.y78g2 : inspectGroups codes78 78 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr78x2,y78g1]
  rfl
theorem V4.Data.y78g3 : inspectGroups codes78 78 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr78x3,y78g2]
  rfl
theorem V4.Data.y78g4 : inspectGroups codes78 78 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr78x4,y78g3]
  rfl
theorem V4.Data.y78g5 : inspectGroups codes78 78 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr78x5,y78g4]
  rfl
theorem V4.Data.y78g6 : inspectGroups codes78 78 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr78x6,y78g5]
  rfl
theorem V4.Data.y78g7 : inspectGroups codes78 78 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr78x7,y78g6]
  rfl
theorem V4.Data.y78g8 : inspectGroups codes78 78 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr78x8,y78g7]
  rfl
theorem V4.Data.y78g9 : inspectGroups codes78 78 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr78x9,y78g8]
  rfl

