import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags38
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes38 (j : Nat) : Tags := [tag1216,tag1217,tag1218,tag1219,tag1220,tag1221,tag1222,tag1223,tag1224,tag1225,tag1226,tag1227,tag1228,tag1229,tag1230,tag1231,tag1232,tag1233,tag1234,tag1235,tag1236,tag1237,tag1238,tag1239,tag1240,tag1241,tag1242,tag1243,tag1244,tag1245,tag1246,tag1247].getD j zeroTags
#kernel_true V4.Data.yr38x0 : oneGroup codes38 38 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr38x1 : oneGroup codes38 38 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr38x2 : oneGroup codes38 38 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr38x3 : oneGroup codes38 38 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr38x4 : oneGroup codes38 38 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr38x5 : oneGroup codes38 38 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr38x6 : oneGroup codes38 38 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr38x7 : oneGroup codes38 38 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr38x8 : oneGroup codes38 38 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr38x9 : oneGroup codes38 38 5 addresses V4.Data.seq 9
theorem V4.Data.y38g0 : inspectGroups codes38 38 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr38x0,inspectGroups]
  rfl
theorem V4.Data.y38g1 : inspectGroups codes38 38 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr38x1,y38g0]
  rfl
theorem V4.Data.y38g2 : inspectGroups codes38 38 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr38x2,y38g1]
  rfl
theorem V4.Data.y38g3 : inspectGroups codes38 38 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr38x3,y38g2]
  rfl
theorem V4.Data.y38g4 : inspectGroups codes38 38 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr38x4,y38g3]
  rfl
theorem V4.Data.y38g5 : inspectGroups codes38 38 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr38x5,y38g4]
  rfl
theorem V4.Data.y38g6 : inspectGroups codes38 38 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr38x6,y38g5]
  rfl
theorem V4.Data.y38g7 : inspectGroups codes38 38 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr38x7,y38g6]
  rfl
theorem V4.Data.y38g8 : inspectGroups codes38 38 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr38x8,y38g7]
  rfl
theorem V4.Data.y38g9 : inspectGroups codes38 38 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr38x9,y38g8]
  rfl

