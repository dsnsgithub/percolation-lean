import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags27
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes27 (j : Nat) : Tags := [tag864,tag865,tag866,tag867,tag868,tag869,tag870,tag871,tag872,tag873,tag874,tag875,tag876,tag877,tag878,tag879,tag880,tag881,tag882,tag883,tag884,tag885,tag886,tag887,tag888,tag889,tag890,tag891,tag892,tag893,tag894,tag895].getD j zeroTags
#kernel_true V4.Data.yr27x0 : oneGroup codes27 27 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr27x1 : oneGroup codes27 27 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr27x2 : oneGroup codes27 27 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr27x3 : oneGroup codes27 27 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr27x4 : oneGroup codes27 27 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr27x5 : oneGroup codes27 27 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr27x6 : oneGroup codes27 27 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr27x7 : oneGroup codes27 27 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr27x8 : oneGroup codes27 27 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr27x9 : oneGroup codes27 27 5 addresses V4.Data.seq 9
theorem V4.Data.y27g0 : inspectGroups codes27 27 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr27x0,inspectGroups]
  rfl
theorem V4.Data.y27g1 : inspectGroups codes27 27 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr27x1,y27g0]
  rfl
theorem V4.Data.y27g2 : inspectGroups codes27 27 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr27x2,y27g1]
  rfl
theorem V4.Data.y27g3 : inspectGroups codes27 27 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr27x3,y27g2]
  rfl
theorem V4.Data.y27g4 : inspectGroups codes27 27 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr27x4,y27g3]
  rfl
theorem V4.Data.y27g5 : inspectGroups codes27 27 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr27x5,y27g4]
  rfl
theorem V4.Data.y27g6 : inspectGroups codes27 27 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr27x6,y27g5]
  rfl
theorem V4.Data.y27g7 : inspectGroups codes27 27 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr27x7,y27g6]
  rfl
theorem V4.Data.y27g8 : inspectGroups codes27 27 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr27x8,y27g7]
  rfl
theorem V4.Data.y27g9 : inspectGroups codes27 27 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr27x9,y27g8]
  rfl

