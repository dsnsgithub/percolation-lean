import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags31
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes31 (j : Nat) : Tags := [tag992,tag993,tag994,tag995,tag996,tag997,tag998,tag999,tag1000,tag1001,tag1002,tag1003,tag1004,tag1005,tag1006,tag1007,tag1008,tag1009,tag1010,tag1011,tag1012,tag1013,tag1014,tag1015,tag1016,tag1017,tag1018,tag1019,tag1020,tag1021,tag1022,tag1023].getD j zeroTags
#kernel_true V4.Data.yr31x0 : oneGroup codes31 31 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr31x1 : oneGroup codes31 31 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr31x2 : oneGroup codes31 31 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr31x3 : oneGroup codes31 31 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr31x4 : oneGroup codes31 31 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr31x5 : oneGroup codes31 31 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr31x6 : oneGroup codes31 31 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr31x7 : oneGroup codes31 31 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr31x8 : oneGroup codes31 31 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr31x9 : oneGroup codes31 31 5 addresses V4.Data.seq 9
theorem V4.Data.y31g0 : inspectGroups codes31 31 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr31x0,inspectGroups]
  rfl
theorem V4.Data.y31g1 : inspectGroups codes31 31 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr31x1,y31g0]
  rfl
theorem V4.Data.y31g2 : inspectGroups codes31 31 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr31x2,y31g1]
  rfl
theorem V4.Data.y31g3 : inspectGroups codes31 31 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr31x3,y31g2]
  rfl
theorem V4.Data.y31g4 : inspectGroups codes31 31 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr31x4,y31g3]
  rfl
theorem V4.Data.y31g5 : inspectGroups codes31 31 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr31x5,y31g4]
  rfl
theorem V4.Data.y31g6 : inspectGroups codes31 31 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr31x6,y31g5]
  rfl
theorem V4.Data.y31g7 : inspectGroups codes31 31 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr31x7,y31g6]
  rfl
theorem V4.Data.y31g8 : inspectGroups codes31 31 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr31x8,y31g7]
  rfl
theorem V4.Data.y31g9 : inspectGroups codes31 31 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr31x9,y31g8]
  rfl

