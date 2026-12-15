import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags87
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes87 (j : Nat) : Tags := [tag2784,tag2785,tag2786,tag2787,tag2788,tag2789,tag2790,tag2791,tag2792,tag2793,tag2794,tag2795,tag2796,tag2797,tag2798,tag2799,tag2800,tag2801,tag2802,tag2803,tag2804,tag2805,tag2806,tag2807,tag2808,tag2809,tag2810,tag2811,tag2812,tag2813,tag2814,tag2815].getD j zeroTags
#kernel_true V4.Data.yr87x0 : oneGroup codes87 87 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr87x1 : oneGroup codes87 87 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr87x2 : oneGroup codes87 87 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr87x3 : oneGroup codes87 87 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr87x4 : oneGroup codes87 87 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr87x5 : oneGroup codes87 87 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr87x6 : oneGroup codes87 87 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr87x7 : oneGroup codes87 87 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr87x8 : oneGroup codes87 87 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr87x9 : oneGroup codes87 87 5 addresses V4.Data.seq 9
theorem V4.Data.y87g0 : inspectGroups codes87 87 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr87x0,inspectGroups]
  rfl
theorem V4.Data.y87g1 : inspectGroups codes87 87 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr87x1,y87g0]
  rfl
theorem V4.Data.y87g2 : inspectGroups codes87 87 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr87x2,y87g1]
  rfl
theorem V4.Data.y87g3 : inspectGroups codes87 87 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr87x3,y87g2]
  rfl
theorem V4.Data.y87g4 : inspectGroups codes87 87 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr87x4,y87g3]
  rfl
theorem V4.Data.y87g5 : inspectGroups codes87 87 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr87x5,y87g4]
  rfl
theorem V4.Data.y87g6 : inspectGroups codes87 87 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr87x6,y87g5]
  rfl
theorem V4.Data.y87g7 : inspectGroups codes87 87 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr87x7,y87g6]
  rfl
theorem V4.Data.y87g8 : inspectGroups codes87 87 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr87x8,y87g7]
  rfl
theorem V4.Data.y87g9 : inspectGroups codes87 87 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr87x9,y87g8]
  rfl

