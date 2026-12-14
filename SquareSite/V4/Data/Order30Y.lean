import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags30
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes30 (j : Nat) : Tags := [tag960,tag961,tag962,tag963,tag964,tag965,tag966,tag967,tag968,tag969,tag970,tag971,tag972,tag973,tag974,tag975,tag976,tag977,tag978,tag979,tag980,tag981,tag982,tag983,tag984,tag985,tag986,tag987,tag988,tag989,tag990,tag991].getD j zeroTags
#kernel_true V4.Data.yr30x0 : oneGroup codes30 30 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr30x1 : oneGroup codes30 30 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr30x2 : oneGroup codes30 30 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr30x3 : oneGroup codes30 30 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr30x4 : oneGroup codes30 30 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr30x5 : oneGroup codes30 30 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr30x6 : oneGroup codes30 30 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr30x7 : oneGroup codes30 30 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr30x8 : oneGroup codes30 30 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr30x9 : oneGroup codes30 30 5 addresses V4.Data.seq 9
theorem V4.Data.y30g0 : inspectGroups codes30 30 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr30x0,inspectGroups]
  rfl
theorem V4.Data.y30g1 : inspectGroups codes30 30 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr30x1,y30g0]
  rfl
theorem V4.Data.y30g2 : inspectGroups codes30 30 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr30x2,y30g1]
  rfl
theorem V4.Data.y30g3 : inspectGroups codes30 30 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr30x3,y30g2]
  rfl
theorem V4.Data.y30g4 : inspectGroups codes30 30 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr30x4,y30g3]
  rfl
theorem V4.Data.y30g5 : inspectGroups codes30 30 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr30x5,y30g4]
  rfl
theorem V4.Data.y30g6 : inspectGroups codes30 30 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr30x6,y30g5]
  rfl
theorem V4.Data.y30g7 : inspectGroups codes30 30 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr30x7,y30g6]
  rfl
theorem V4.Data.y30g8 : inspectGroups codes30 30 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr30x8,y30g7]
  rfl
theorem V4.Data.y30g9 : inspectGroups codes30 30 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr30x9,y30g8]
  rfl

