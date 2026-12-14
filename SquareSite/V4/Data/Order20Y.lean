import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags20
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes20 (j : Nat) : Tags := [tag640,tag641,tag642,tag643,tag644,tag645,tag646,tag647,tag648,tag649,tag650,tag651,tag652,tag653,tag654,tag655,tag656,tag657,tag658,tag659,tag660,tag661,tag662,tag663,tag664,tag665,tag666,tag667,tag668,tag669,tag670,tag671].getD j zeroTags
#kernel_true V4.Data.yr20x0 : oneGroup codes20 20 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr20x1 : oneGroup codes20 20 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr20x2 : oneGroup codes20 20 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr20x3 : oneGroup codes20 20 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr20x4 : oneGroup codes20 20 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr20x5 : oneGroup codes20 20 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr20x6 : oneGroup codes20 20 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr20x7 : oneGroup codes20 20 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr20x8 : oneGroup codes20 20 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr20x9 : oneGroup codes20 20 5 addresses V4.Data.seq 9
theorem V4.Data.y20g0 : inspectGroups codes20 20 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr20x0,inspectGroups]
  rfl
theorem V4.Data.y20g1 : inspectGroups codes20 20 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr20x1,y20g0]
  rfl
theorem V4.Data.y20g2 : inspectGroups codes20 20 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr20x2,y20g1]
  rfl
theorem V4.Data.y20g3 : inspectGroups codes20 20 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr20x3,y20g2]
  rfl
theorem V4.Data.y20g4 : inspectGroups codes20 20 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr20x4,y20g3]
  rfl
theorem V4.Data.y20g5 : inspectGroups codes20 20 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr20x5,y20g4]
  rfl
theorem V4.Data.y20g6 : inspectGroups codes20 20 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr20x6,y20g5]
  rfl
theorem V4.Data.y20g7 : inspectGroups codes20 20 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr20x7,y20g6]
  rfl
theorem V4.Data.y20g8 : inspectGroups codes20 20 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr20x8,y20g7]
  rfl
theorem V4.Data.y20g9 : inspectGroups codes20 20 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr20x9,y20g8]
  rfl

