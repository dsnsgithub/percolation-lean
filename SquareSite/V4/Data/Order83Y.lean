import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags83
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes83 (j : Nat) : Tags := [tag2656,tag2657,tag2658,tag2659,tag2660,tag2661,tag2662,tag2663,tag2664,tag2665,tag2666,tag2667,tag2668,tag2669,tag2670,tag2671,tag2672,tag2673,tag2674,tag2675,tag2676,tag2677,tag2678,tag2679,tag2680,tag2681,tag2682,tag2683,tag2684,tag2685,tag2686,tag2687].getD j zeroTags
#kernel_true V4.Data.yr83x0 : oneGroup codes83 83 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr83x1 : oneGroup codes83 83 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr83x2 : oneGroup codes83 83 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr83x3 : oneGroup codes83 83 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr83x4 : oneGroup codes83 83 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr83x5 : oneGroup codes83 83 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr83x6 : oneGroup codes83 83 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr83x7 : oneGroup codes83 83 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr83x8 : oneGroup codes83 83 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr83x9 : oneGroup codes83 83 5 addresses V4.Data.seq 9
theorem V4.Data.y83g0 : inspectGroups codes83 83 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr83x0,inspectGroups]
  rfl
theorem V4.Data.y83g1 : inspectGroups codes83 83 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr83x1,y83g0]
  rfl
theorem V4.Data.y83g2 : inspectGroups codes83 83 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr83x2,y83g1]
  rfl
theorem V4.Data.y83g3 : inspectGroups codes83 83 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr83x3,y83g2]
  rfl
theorem V4.Data.y83g4 : inspectGroups codes83 83 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr83x4,y83g3]
  rfl
theorem V4.Data.y83g5 : inspectGroups codes83 83 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr83x5,y83g4]
  rfl
theorem V4.Data.y83g6 : inspectGroups codes83 83 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr83x6,y83g5]
  rfl
theorem V4.Data.y83g7 : inspectGroups codes83 83 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr83x7,y83g6]
  rfl
theorem V4.Data.y83g8 : inspectGroups codes83 83 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr83x8,y83g7]
  rfl
theorem V4.Data.y83g9 : inspectGroups codes83 83 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr83x9,y83g8]
  rfl

