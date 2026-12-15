import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes0 (j : Nat) : Tags := [tag0,tag1,tag2,tag3,tag4,tag5,tag6,tag7,tag8,tag9,tag10,tag11,tag12,tag13,tag14,tag15,tag16,tag17,tag18,tag19,tag20,tag21,tag22,tag23,tag24,tag25,tag26,tag27,tag28,tag29,tag30,tag31].getD j zeroTags
#kernel_true V4.Data.yr0x0 : oneGroup codes0 0 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr0x1 : oneGroup codes0 0 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr0x2 : oneGroup codes0 0 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr0x3 : oneGroup codes0 0 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr0x4 : oneGroup codes0 0 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr0x5 : oneGroup codes0 0 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr0x6 : oneGroup codes0 0 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr0x7 : oneGroup codes0 0 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr0x8 : oneGroup codes0 0 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr0x9 : oneGroup codes0 0 5 addresses V4.Data.seq 9
theorem V4.Data.y0g0 : inspectGroups codes0 0 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr0x0,inspectGroups]
  rfl
theorem V4.Data.y0g1 : inspectGroups codes0 0 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr0x1,y0g0]
  rfl
theorem V4.Data.y0g2 : inspectGroups codes0 0 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr0x2,y0g1]
  rfl
theorem V4.Data.y0g3 : inspectGroups codes0 0 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr0x3,y0g2]
  rfl
theorem V4.Data.y0g4 : inspectGroups codes0 0 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr0x4,y0g3]
  rfl
theorem V4.Data.y0g5 : inspectGroups codes0 0 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr0x5,y0g4]
  rfl
theorem V4.Data.y0g6 : inspectGroups codes0 0 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr0x6,y0g5]
  rfl
theorem V4.Data.y0g7 : inspectGroups codes0 0 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr0x7,y0g6]
  rfl
theorem V4.Data.y0g8 : inspectGroups codes0 0 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr0x8,y0g7]
  rfl
theorem V4.Data.y0g9 : inspectGroups codes0 0 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr0x9,y0g8]
  rfl

