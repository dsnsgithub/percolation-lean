import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags79
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes79 (j : Nat) : Tags := [tag2528,tag2529,tag2530,tag2531,tag2532,tag2533,tag2534,tag2535,tag2536,tag2537,tag2538,tag2539,tag2540,tag2541,tag2542,tag2543,tag2544,tag2545,tag2546,tag2547,tag2548,tag2549,tag2550,tag2551,tag2552,tag2553,tag2554,tag2555,tag2556,tag2557,tag2558,tag2559].getD j zeroTags
#kernel_true V4.Data.yr79x0 : oneGroup codes79 79 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr79x1 : oneGroup codes79 79 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr79x2 : oneGroup codes79 79 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr79x3 : oneGroup codes79 79 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr79x4 : oneGroup codes79 79 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr79x5 : oneGroup codes79 79 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr79x6 : oneGroup codes79 79 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr79x7 : oneGroup codes79 79 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr79x8 : oneGroup codes79 79 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr79x9 : oneGroup codes79 79 5 addresses V4.Data.seq 9
theorem V4.Data.y79g0 : inspectGroups codes79 79 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr79x0,inspectGroups]
  rfl
theorem V4.Data.y79g1 : inspectGroups codes79 79 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr79x1,y79g0]
  rfl
theorem V4.Data.y79g2 : inspectGroups codes79 79 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr79x2,y79g1]
  rfl
theorem V4.Data.y79g3 : inspectGroups codes79 79 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr79x3,y79g2]
  rfl
theorem V4.Data.y79g4 : inspectGroups codes79 79 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr79x4,y79g3]
  rfl
theorem V4.Data.y79g5 : inspectGroups codes79 79 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr79x5,y79g4]
  rfl
theorem V4.Data.y79g6 : inspectGroups codes79 79 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr79x6,y79g5]
  rfl
theorem V4.Data.y79g7 : inspectGroups codes79 79 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr79x7,y79g6]
  rfl
theorem V4.Data.y79g8 : inspectGroups codes79 79 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr79x8,y79g7]
  rfl
theorem V4.Data.y79g9 : inspectGroups codes79 79 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr79x9,y79g8]
  rfl

