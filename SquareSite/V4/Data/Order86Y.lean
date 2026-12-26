import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags86
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes86 (j : Nat) : Tags := [tag2752,tag2753,tag2754,tag2755,tag2756,tag2757,tag2758,tag2759,tag2760,tag2761,tag2762,tag2763,tag2764,tag2765,tag2766,tag2767,tag2768,tag2769,tag2770,tag2771,tag2772,tag2773,tag2774,tag2775,tag2776,tag2777,tag2778,tag2779,tag2780,tag2781,tag2782,tag2783].getD j zeroTags
#kernel_true V4.Data.yr86x0 : oneGroup codes86 86 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr86x1 : oneGroup codes86 86 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr86x2 : oneGroup codes86 86 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr86x3 : oneGroup codes86 86 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr86x4 : oneGroup codes86 86 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr86x5 : oneGroup codes86 86 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr86x6 : oneGroup codes86 86 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr86x7 : oneGroup codes86 86 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr86x8 : oneGroup codes86 86 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr86x9 : oneGroup codes86 86 5 addresses V4.Data.seq 9
theorem V4.Data.y86g0 : inspectGroups codes86 86 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr86x0,inspectGroups]
  rfl
theorem V4.Data.y86g1 : inspectGroups codes86 86 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr86x1,y86g0]
  rfl
theorem V4.Data.y86g2 : inspectGroups codes86 86 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr86x2,y86g1]
  rfl
theorem V4.Data.y86g3 : inspectGroups codes86 86 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr86x3,y86g2]
  rfl
theorem V4.Data.y86g4 : inspectGroups codes86 86 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr86x4,y86g3]
  rfl
theorem V4.Data.y86g5 : inspectGroups codes86 86 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr86x5,y86g4]
  rfl
theorem V4.Data.y86g6 : inspectGroups codes86 86 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr86x6,y86g5]
  rfl
theorem V4.Data.y86g7 : inspectGroups codes86 86 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr86x7,y86g6]
  rfl
theorem V4.Data.y86g8 : inspectGroups codes86 86 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr86x8,y86g7]
  rfl
theorem V4.Data.y86g9 : inspectGroups codes86 86 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr86x9,y86g8]
  rfl

