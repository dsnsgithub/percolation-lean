import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags80
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes80 (j : Nat) : Tags := [tag2560,tag2561,tag2562,tag2563,tag2564,tag2565,tag2566,tag2567,tag2568,tag2569,tag2570,tag2571,tag2572,tag2573,tag2574,tag2575,tag2576,tag2577,tag2578,tag2579,tag2580,tag2581,tag2582,tag2583,tag2584,tag2585,tag2586,tag2587,tag2588,tag2589,tag2590,tag2591].getD j zeroTags
#kernel_true V4.Data.yr80x0 : oneGroup codes80 80 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr80x1 : oneGroup codes80 80 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr80x2 : oneGroup codes80 80 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr80x3 : oneGroup codes80 80 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr80x4 : oneGroup codes80 80 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr80x5 : oneGroup codes80 80 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr80x6 : oneGroup codes80 80 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr80x7 : oneGroup codes80 80 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr80x8 : oneGroup codes80 80 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr80x9 : oneGroup codes80 80 5 addresses V4.Data.seq 9
theorem V4.Data.y80g0 : inspectGroups codes80 80 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr80x0,inspectGroups]
  rfl
theorem V4.Data.y80g1 : inspectGroups codes80 80 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr80x1,y80g0]
  rfl
theorem V4.Data.y80g2 : inspectGroups codes80 80 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr80x2,y80g1]
  rfl
theorem V4.Data.y80g3 : inspectGroups codes80 80 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr80x3,y80g2]
  rfl
theorem V4.Data.y80g4 : inspectGroups codes80 80 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr80x4,y80g3]
  rfl
theorem V4.Data.y80g5 : inspectGroups codes80 80 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr80x5,y80g4]
  rfl
theorem V4.Data.y80g6 : inspectGroups codes80 80 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr80x6,y80g5]
  rfl
theorem V4.Data.y80g7 : inspectGroups codes80 80 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr80x7,y80g6]
  rfl
theorem V4.Data.y80g8 : inspectGroups codes80 80 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr80x8,y80g7]
  rfl
theorem V4.Data.y80g9 : inspectGroups codes80 80 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr80x9,y80g8]
  rfl

