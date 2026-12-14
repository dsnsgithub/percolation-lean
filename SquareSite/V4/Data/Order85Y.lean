import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags85
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes85 (j : Nat) : Tags := [tag2720,tag2721,tag2722,tag2723,tag2724,tag2725,tag2726,tag2727,tag2728,tag2729,tag2730,tag2731,tag2732,tag2733,tag2734,tag2735,tag2736,tag2737,tag2738,tag2739,tag2740,tag2741,tag2742,tag2743,tag2744,tag2745,tag2746,tag2747,tag2748,tag2749,tag2750,tag2751].getD j zeroTags
#kernel_true V4.Data.yr85x0 : oneGroup codes85 85 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr85x1 : oneGroup codes85 85 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr85x2 : oneGroup codes85 85 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr85x3 : oneGroup codes85 85 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr85x4 : oneGroup codes85 85 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr85x5 : oneGroup codes85 85 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr85x6 : oneGroup codes85 85 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr85x7 : oneGroup codes85 85 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr85x8 : oneGroup codes85 85 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr85x9 : oneGroup codes85 85 5 addresses V4.Data.seq 9
theorem V4.Data.y85g0 : inspectGroups codes85 85 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr85x0,inspectGroups]
  rfl
theorem V4.Data.y85g1 : inspectGroups codes85 85 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr85x1,y85g0]
  rfl
theorem V4.Data.y85g2 : inspectGroups codes85 85 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr85x2,y85g1]
  rfl
theorem V4.Data.y85g3 : inspectGroups codes85 85 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr85x3,y85g2]
  rfl
theorem V4.Data.y85g4 : inspectGroups codes85 85 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr85x4,y85g3]
  rfl
theorem V4.Data.y85g5 : inspectGroups codes85 85 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr85x5,y85g4]
  rfl
theorem V4.Data.y85g6 : inspectGroups codes85 85 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr85x6,y85g5]
  rfl
theorem V4.Data.y85g7 : inspectGroups codes85 85 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr85x7,y85g6]
  rfl
theorem V4.Data.y85g8 : inspectGroups codes85 85 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr85x8,y85g7]
  rfl
theorem V4.Data.y85g9 : inspectGroups codes85 85 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr85x9,y85g8]
  rfl

