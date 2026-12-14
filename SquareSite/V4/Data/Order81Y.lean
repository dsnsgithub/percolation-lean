import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags81
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes81 (j : Nat) : Tags := [tag2592,tag2593,tag2594,tag2595,tag2596,tag2597,tag2598,tag2599,tag2600,tag2601,tag2602,tag2603,tag2604,tag2605,tag2606,tag2607,tag2608,tag2609,tag2610,tag2611,tag2612,tag2613,tag2614,tag2615,tag2616,tag2617,tag2618,tag2619,tag2620,tag2621,tag2622,tag2623].getD j zeroTags
#kernel_true V4.Data.yr81x0 : oneGroup codes81 81 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr81x1 : oneGroup codes81 81 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr81x2 : oneGroup codes81 81 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr81x3 : oneGroup codes81 81 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr81x4 : oneGroup codes81 81 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr81x5 : oneGroup codes81 81 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr81x6 : oneGroup codes81 81 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr81x7 : oneGroup codes81 81 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr81x8 : oneGroup codes81 81 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr81x9 : oneGroup codes81 81 5 addresses V4.Data.seq 9
theorem V4.Data.y81g0 : inspectGroups codes81 81 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr81x0,inspectGroups]
  rfl
theorem V4.Data.y81g1 : inspectGroups codes81 81 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr81x1,y81g0]
  rfl
theorem V4.Data.y81g2 : inspectGroups codes81 81 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr81x2,y81g1]
  rfl
theorem V4.Data.y81g3 : inspectGroups codes81 81 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr81x3,y81g2]
  rfl
theorem V4.Data.y81g4 : inspectGroups codes81 81 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr81x4,y81g3]
  rfl
theorem V4.Data.y81g5 : inspectGroups codes81 81 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr81x5,y81g4]
  rfl
theorem V4.Data.y81g6 : inspectGroups codes81 81 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr81x6,y81g5]
  rfl
theorem V4.Data.y81g7 : inspectGroups codes81 81 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr81x7,y81g6]
  rfl
theorem V4.Data.y81g8 : inspectGroups codes81 81 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr81x8,y81g7]
  rfl
theorem V4.Data.y81g9 : inspectGroups codes81 81 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr81x9,y81g8]
  rfl

