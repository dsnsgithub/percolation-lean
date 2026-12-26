import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags33
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes33 (j : Nat) : Tags := [tag1056,tag1057,tag1058,tag1059,tag1060,tag1061,tag1062,tag1063,tag1064,tag1065,tag1066,tag1067,tag1068,tag1069,tag1070,tag1071,tag1072,tag1073,tag1074,tag1075,tag1076,tag1077,tag1078,tag1079,tag1080,tag1081,tag1082,tag1083,tag1084,tag1085,tag1086,tag1087].getD j zeroTags
#kernel_true V4.Data.yr33x0 : oneGroup codes33 33 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr33x1 : oneGroup codes33 33 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr33x2 : oneGroup codes33 33 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr33x3 : oneGroup codes33 33 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr33x4 : oneGroup codes33 33 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr33x5 : oneGroup codes33 33 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr33x6 : oneGroup codes33 33 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr33x7 : oneGroup codes33 33 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr33x8 : oneGroup codes33 33 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr33x9 : oneGroup codes33 33 5 addresses V4.Data.seq 9
theorem V4.Data.y33g0 : inspectGroups codes33 33 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr33x0,inspectGroups]
  rfl
theorem V4.Data.y33g1 : inspectGroups codes33 33 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr33x1,y33g0]
  rfl
theorem V4.Data.y33g2 : inspectGroups codes33 33 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr33x2,y33g1]
  rfl
theorem V4.Data.y33g3 : inspectGroups codes33 33 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr33x3,y33g2]
  rfl
theorem V4.Data.y33g4 : inspectGroups codes33 33 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr33x4,y33g3]
  rfl
theorem V4.Data.y33g5 : inspectGroups codes33 33 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr33x5,y33g4]
  rfl
theorem V4.Data.y33g6 : inspectGroups codes33 33 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr33x6,y33g5]
  rfl
theorem V4.Data.y33g7 : inspectGroups codes33 33 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr33x7,y33g6]
  rfl
theorem V4.Data.y33g8 : inspectGroups codes33 33 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr33x8,y33g7]
  rfl
theorem V4.Data.y33g9 : inspectGroups codes33 33 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr33x9,y33g8]
  rfl

