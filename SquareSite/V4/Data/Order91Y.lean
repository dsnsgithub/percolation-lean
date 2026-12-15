import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags91
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes91 (j : Nat) : Tags := [tag2912,tag2913,tag2914,tag2915,tag2916,tag2917,tag2918,tag2919,tag2920,tag2921,tag2922,tag2923,tag2924,tag2925,tag2926,tag2927,tag2928,tag2929,tag2930,tag2931,tag2932,tag2933].getD j zeroTags
#kernel_true V4.Data.yr91x0 : oneGroup codes91 91 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr91x1 : oneGroup codes91 91 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr91x2 : oneGroup codes91 91 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr91x3 : oneGroup codes91 91 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr91x4 : oneGroup codes91 91 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr91x5 : oneGroup codes91 91 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr91x6 : oneGroup codes91 91 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr91x7 : oneGroup codes91 91 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr91x8 : oneGroup codes91 91 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr91x9 : oneGroup codes91 91 5 addresses V4.Data.seq 9
theorem V4.Data.y91g0 : inspectGroups codes91 91 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr91x0,inspectGroups]
  rfl
theorem V4.Data.y91g1 : inspectGroups codes91 91 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr91x1,y91g0]
  rfl
theorem V4.Data.y91g2 : inspectGroups codes91 91 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr91x2,y91g1]
  rfl
theorem V4.Data.y91g3 : inspectGroups codes91 91 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr91x3,y91g2]
  rfl
theorem V4.Data.y91g4 : inspectGroups codes91 91 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr91x4,y91g3]
  rfl
theorem V4.Data.y91g5 : inspectGroups codes91 91 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr91x5,y91g4]
  rfl
theorem V4.Data.y91g6 : inspectGroups codes91 91 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr91x6,y91g5]
  rfl
theorem V4.Data.y91g7 : inspectGroups codes91 91 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr91x7,y91g6]
  rfl
theorem V4.Data.y91g8 : inspectGroups codes91 91 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr91x8,y91g7]
  rfl
theorem V4.Data.y91g9 : inspectGroups codes91 91 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr91x9,y91g8]
  rfl

