import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags32
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes32 (j : Nat) : Tags := [tag1024,tag1025,tag1026,tag1027,tag1028,tag1029,tag1030,tag1031,tag1032,tag1033,tag1034,tag1035,tag1036,tag1037,tag1038,tag1039,tag1040,tag1041,tag1042,tag1043,tag1044,tag1045,tag1046,tag1047,tag1048,tag1049,tag1050,tag1051,tag1052,tag1053,tag1054,tag1055].getD j zeroTags
#kernel_true V4.Data.yr32x0 : oneGroup codes32 32 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr32x1 : oneGroup codes32 32 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr32x2 : oneGroup codes32 32 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr32x3 : oneGroup codes32 32 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr32x4 : oneGroup codes32 32 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr32x5 : oneGroup codes32 32 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr32x6 : oneGroup codes32 32 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr32x7 : oneGroup codes32 32 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr32x8 : oneGroup codes32 32 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr32x9 : oneGroup codes32 32 5 addresses V4.Data.seq 9
theorem V4.Data.y32g0 : inspectGroups codes32 32 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr32x0,inspectGroups]
  rfl
theorem V4.Data.y32g1 : inspectGroups codes32 32 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr32x1,y32g0]
  rfl
theorem V4.Data.y32g2 : inspectGroups codes32 32 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr32x2,y32g1]
  rfl
theorem V4.Data.y32g3 : inspectGroups codes32 32 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr32x3,y32g2]
  rfl
theorem V4.Data.y32g4 : inspectGroups codes32 32 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr32x4,y32g3]
  rfl
theorem V4.Data.y32g5 : inspectGroups codes32 32 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr32x5,y32g4]
  rfl
theorem V4.Data.y32g6 : inspectGroups codes32 32 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr32x6,y32g5]
  rfl
theorem V4.Data.y32g7 : inspectGroups codes32 32 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr32x7,y32g6]
  rfl
theorem V4.Data.y32g8 : inspectGroups codes32 32 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr32x8,y32g7]
  rfl
theorem V4.Data.y32g9 : inspectGroups codes32 32 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr32x9,y32g8]
  rfl

