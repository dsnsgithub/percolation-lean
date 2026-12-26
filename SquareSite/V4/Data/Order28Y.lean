import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags28
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes28 (j : Nat) : Tags := [tag896,tag897,tag898,tag899,tag900,tag901,tag902,tag903,tag904,tag905,tag906,tag907,tag908,tag909,tag910,tag911,tag912,tag913,tag914,tag915,tag916,tag917,tag918,tag919,tag920,tag921,tag922,tag923,tag924,tag925,tag926,tag927].getD j zeroTags
#kernel_true V4.Data.yr28x0 : oneGroup codes28 28 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr28x1 : oneGroup codes28 28 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr28x2 : oneGroup codes28 28 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr28x3 : oneGroup codes28 28 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr28x4 : oneGroup codes28 28 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr28x5 : oneGroup codes28 28 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr28x6 : oneGroup codes28 28 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr28x7 : oneGroup codes28 28 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr28x8 : oneGroup codes28 28 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr28x9 : oneGroup codes28 28 5 addresses V4.Data.seq 9
theorem V4.Data.y28g0 : inspectGroups codes28 28 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr28x0,inspectGroups]
  rfl
theorem V4.Data.y28g1 : inspectGroups codes28 28 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr28x1,y28g0]
  rfl
theorem V4.Data.y28g2 : inspectGroups codes28 28 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr28x2,y28g1]
  rfl
theorem V4.Data.y28g3 : inspectGroups codes28 28 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr28x3,y28g2]
  rfl
theorem V4.Data.y28g4 : inspectGroups codes28 28 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr28x4,y28g3]
  rfl
theorem V4.Data.y28g5 : inspectGroups codes28 28 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr28x5,y28g4]
  rfl
theorem V4.Data.y28g6 : inspectGroups codes28 28 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr28x6,y28g5]
  rfl
theorem V4.Data.y28g7 : inspectGroups codes28 28 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr28x7,y28g6]
  rfl
theorem V4.Data.y28g8 : inspectGroups codes28 28 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr28x8,y28g7]
  rfl
theorem V4.Data.y28g9 : inspectGroups codes28 28 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr28x9,y28g8]
  rfl

