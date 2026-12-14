import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags88
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes88 (j : Nat) : Tags := [tag2816,tag2817,tag2818,tag2819,tag2820,tag2821,tag2822,tag2823,tag2824,tag2825,tag2826,tag2827,tag2828,tag2829,tag2830,tag2831,tag2832,tag2833,tag2834,tag2835,tag2836,tag2837,tag2838,tag2839,tag2840,tag2841,tag2842,tag2843,tag2844,tag2845,tag2846,tag2847].getD j zeroTags
#kernel_true V4.Data.yr88x0 : oneGroup codes88 88 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr88x1 : oneGroup codes88 88 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr88x2 : oneGroup codes88 88 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr88x3 : oneGroup codes88 88 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr88x4 : oneGroup codes88 88 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr88x5 : oneGroup codes88 88 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr88x6 : oneGroup codes88 88 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr88x7 : oneGroup codes88 88 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr88x8 : oneGroup codes88 88 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr88x9 : oneGroup codes88 88 5 addresses V4.Data.seq 9
theorem V4.Data.y88g0 : inspectGroups codes88 88 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr88x0,inspectGroups]
  rfl
theorem V4.Data.y88g1 : inspectGroups codes88 88 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr88x1,y88g0]
  rfl
theorem V4.Data.y88g2 : inspectGroups codes88 88 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr88x2,y88g1]
  rfl
theorem V4.Data.y88g3 : inspectGroups codes88 88 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr88x3,y88g2]
  rfl
theorem V4.Data.y88g4 : inspectGroups codes88 88 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr88x4,y88g3]
  rfl
theorem V4.Data.y88g5 : inspectGroups codes88 88 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr88x5,y88g4]
  rfl
theorem V4.Data.y88g6 : inspectGroups codes88 88 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr88x6,y88g5]
  rfl
theorem V4.Data.y88g7 : inspectGroups codes88 88 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr88x7,y88g6]
  rfl
theorem V4.Data.y88g8 : inspectGroups codes88 88 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr88x8,y88g7]
  rfl
theorem V4.Data.y88g9 : inspectGroups codes88 88 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr88x9,y88g8]
  rfl

