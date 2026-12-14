import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags41
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes41 (j : Nat) : Tags := [tag1312,tag1313,tag1314,tag1315,tag1316,tag1317,tag1318,tag1319,tag1320,tag1321,tag1322,tag1323,tag1324,tag1325,tag1326,tag1327,tag1328,tag1329,tag1330,tag1331,tag1332,tag1333,tag1334,tag1335,tag1336,tag1337,tag1338,tag1339,tag1340,tag1341,tag1342,tag1343].getD j zeroTags
#kernel_true V4.Data.yr41x0 : oneGroup codes41 41 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr41x1 : oneGroup codes41 41 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr41x2 : oneGroup codes41 41 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr41x3 : oneGroup codes41 41 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr41x4 : oneGroup codes41 41 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr41x5 : oneGroup codes41 41 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr41x6 : oneGroup codes41 41 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr41x7 : oneGroup codes41 41 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr41x8 : oneGroup codes41 41 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr41x9 : oneGroup codes41 41 5 addresses V4.Data.seq 9
theorem V4.Data.y41g0 : inspectGroups codes41 41 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr41x0,inspectGroups]
  rfl
theorem V4.Data.y41g1 : inspectGroups codes41 41 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr41x1,y41g0]
  rfl
theorem V4.Data.y41g2 : inspectGroups codes41 41 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr41x2,y41g1]
  rfl
theorem V4.Data.y41g3 : inspectGroups codes41 41 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr41x3,y41g2]
  rfl
theorem V4.Data.y41g4 : inspectGroups codes41 41 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr41x4,y41g3]
  rfl
theorem V4.Data.y41g5 : inspectGroups codes41 41 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr41x5,y41g4]
  rfl
theorem V4.Data.y41g6 : inspectGroups codes41 41 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr41x6,y41g5]
  rfl
theorem V4.Data.y41g7 : inspectGroups codes41 41 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr41x7,y41g6]
  rfl
theorem V4.Data.y41g8 : inspectGroups codes41 41 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr41x8,y41g7]
  rfl
theorem V4.Data.y41g9 : inspectGroups codes41 41 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr41x9,y41g8]
  rfl

