import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags6
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes6 (j : Nat) : Tags := [tag192,tag193,tag194,tag195,tag196,tag197,tag198,tag199,tag200,tag201,tag202,tag203,tag204,tag205,tag206,tag207,tag208,tag209,tag210,tag211,tag212,tag213,tag214,tag215,tag216,tag217,tag218,tag219,tag220,tag221,tag222,tag223].getD j zeroTags
#kernel_true V4.Data.yr6x0 : oneGroup codes6 6 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr6x1 : oneGroup codes6 6 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr6x2 : oneGroup codes6 6 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr6x3 : oneGroup codes6 6 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr6x4 : oneGroup codes6 6 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr6x5 : oneGroup codes6 6 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr6x6 : oneGroup codes6 6 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr6x7 : oneGroup codes6 6 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr6x8 : oneGroup codes6 6 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr6x9 : oneGroup codes6 6 5 addresses V4.Data.seq 9
theorem V4.Data.y6g0 : inspectGroups codes6 6 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr6x0,inspectGroups]
  rfl
theorem V4.Data.y6g1 : inspectGroups codes6 6 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr6x1,y6g0]
  rfl
theorem V4.Data.y6g2 : inspectGroups codes6 6 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr6x2,y6g1]
  rfl
theorem V4.Data.y6g3 : inspectGroups codes6 6 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr6x3,y6g2]
  rfl
theorem V4.Data.y6g4 : inspectGroups codes6 6 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr6x4,y6g3]
  rfl
theorem V4.Data.y6g5 : inspectGroups codes6 6 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr6x5,y6g4]
  rfl
theorem V4.Data.y6g6 : inspectGroups codes6 6 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr6x6,y6g5]
  rfl
theorem V4.Data.y6g7 : inspectGroups codes6 6 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr6x7,y6g6]
  rfl
theorem V4.Data.y6g8 : inspectGroups codes6 6 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr6x8,y6g7]
  rfl
theorem V4.Data.y6g9 : inspectGroups codes6 6 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr6x9,y6g8]
  rfl

