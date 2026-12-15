import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags18
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes18 (j : Nat) : Tags := [tag576,tag577,tag578,tag579,tag580,tag581,tag582,tag583,tag584,tag585,tag586,tag587,tag588,tag589,tag590,tag591,tag592,tag593,tag594,tag595,tag596,tag597,tag598,tag599,tag600,tag601,tag602,tag603,tag604,tag605,tag606,tag607].getD j zeroTags
#kernel_true V4.Data.yr18x0 : oneGroup codes18 18 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr18x1 : oneGroup codes18 18 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr18x2 : oneGroup codes18 18 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr18x3 : oneGroup codes18 18 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr18x4 : oneGroup codes18 18 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr18x5 : oneGroup codes18 18 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr18x6 : oneGroup codes18 18 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr18x7 : oneGroup codes18 18 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr18x8 : oneGroup codes18 18 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr18x9 : oneGroup codes18 18 5 addresses V4.Data.seq 9
theorem V4.Data.y18g0 : inspectGroups codes18 18 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr18x0,inspectGroups]
  rfl
theorem V4.Data.y18g1 : inspectGroups codes18 18 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr18x1,y18g0]
  rfl
theorem V4.Data.y18g2 : inspectGroups codes18 18 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr18x2,y18g1]
  rfl
theorem V4.Data.y18g3 : inspectGroups codes18 18 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr18x3,y18g2]
  rfl
theorem V4.Data.y18g4 : inspectGroups codes18 18 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr18x4,y18g3]
  rfl
theorem V4.Data.y18g5 : inspectGroups codes18 18 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr18x5,y18g4]
  rfl
theorem V4.Data.y18g6 : inspectGroups codes18 18 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr18x6,y18g5]
  rfl
theorem V4.Data.y18g7 : inspectGroups codes18 18 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr18x7,y18g6]
  rfl
theorem V4.Data.y18g8 : inspectGroups codes18 18 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr18x8,y18g7]
  rfl
theorem V4.Data.y18g9 : inspectGroups codes18 18 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr18x9,y18g8]
  rfl

