import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags84
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes84 (j : Nat) : Tags := [tag2688,tag2689,tag2690,tag2691,tag2692,tag2693,tag2694,tag2695,tag2696,tag2697,tag2698,tag2699,tag2700,tag2701,tag2702,tag2703,tag2704,tag2705,tag2706,tag2707,tag2708,tag2709,tag2710,tag2711,tag2712,tag2713,tag2714,tag2715,tag2716,tag2717,tag2718,tag2719].getD j zeroTags
#kernel_true V4.Data.yr84x0 : oneGroup codes84 84 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr84x1 : oneGroup codes84 84 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr84x2 : oneGroup codes84 84 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr84x3 : oneGroup codes84 84 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr84x4 : oneGroup codes84 84 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr84x5 : oneGroup codes84 84 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr84x6 : oneGroup codes84 84 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr84x7 : oneGroup codes84 84 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr84x8 : oneGroup codes84 84 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr84x9 : oneGroup codes84 84 5 addresses V4.Data.seq 9
theorem V4.Data.y84g0 : inspectGroups codes84 84 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr84x0,inspectGroups]
  rfl
theorem V4.Data.y84g1 : inspectGroups codes84 84 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr84x1,y84g0]
  rfl
theorem V4.Data.y84g2 : inspectGroups codes84 84 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr84x2,y84g1]
  rfl
theorem V4.Data.y84g3 : inspectGroups codes84 84 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr84x3,y84g2]
  rfl
theorem V4.Data.y84g4 : inspectGroups codes84 84 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr84x4,y84g3]
  rfl
theorem V4.Data.y84g5 : inspectGroups codes84 84 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr84x5,y84g4]
  rfl
theorem V4.Data.y84g6 : inspectGroups codes84 84 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr84x6,y84g5]
  rfl
theorem V4.Data.y84g7 : inspectGroups codes84 84 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr84x7,y84g6]
  rfl
theorem V4.Data.y84g8 : inspectGroups codes84 84 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr84x8,y84g7]
  rfl
theorem V4.Data.y84g9 : inspectGroups codes84 84 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr84x9,y84g8]
  rfl

