import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags22
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes22 (j : Nat) : Tags := [tag704,tag705,tag706,tag707,tag708,tag709,tag710,tag711,tag712,tag713,tag714,tag715,tag716,tag717,tag718,tag719,tag720,tag721,tag722,tag723,tag724,tag725,tag726,tag727,tag728,tag729,tag730,tag731,tag732,tag733,tag734,tag735].getD j zeroTags
#kernel_true V4.Data.yr22x0 : oneGroup codes22 22 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr22x1 : oneGroup codes22 22 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr22x2 : oneGroup codes22 22 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr22x3 : oneGroup codes22 22 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr22x4 : oneGroup codes22 22 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr22x5 : oneGroup codes22 22 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr22x6 : oneGroup codes22 22 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr22x7 : oneGroup codes22 22 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr22x8 : oneGroup codes22 22 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr22x9 : oneGroup codes22 22 5 addresses V4.Data.seq 9
theorem V4.Data.y22g0 : inspectGroups codes22 22 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr22x0,inspectGroups]
  rfl
theorem V4.Data.y22g1 : inspectGroups codes22 22 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr22x1,y22g0]
  rfl
theorem V4.Data.y22g2 : inspectGroups codes22 22 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr22x2,y22g1]
  rfl
theorem V4.Data.y22g3 : inspectGroups codes22 22 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr22x3,y22g2]
  rfl
theorem V4.Data.y22g4 : inspectGroups codes22 22 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr22x4,y22g3]
  rfl
theorem V4.Data.y22g5 : inspectGroups codes22 22 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr22x5,y22g4]
  rfl
theorem V4.Data.y22g6 : inspectGroups codes22 22 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr22x6,y22g5]
  rfl
theorem V4.Data.y22g7 : inspectGroups codes22 22 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr22x7,y22g6]
  rfl
theorem V4.Data.y22g8 : inspectGroups codes22 22 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr22x8,y22g7]
  rfl
theorem V4.Data.y22g9 : inspectGroups codes22 22 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr22x9,y22g8]
  rfl

