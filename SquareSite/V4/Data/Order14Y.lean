import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags14
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes14 (j : Nat) : Tags := [tag448,tag449,tag450,tag451,tag452,tag453,tag454,tag455,tag456,tag457,tag458,tag459,tag460,tag461,tag462,tag463,tag464,tag465,tag466,tag467,tag468,tag469,tag470,tag471,tag472,tag473,tag474,tag475,tag476,tag477,tag478,tag479].getD j zeroTags
#kernel_true V4.Data.yr14x0 : oneGroup codes14 14 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr14x1 : oneGroup codes14 14 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr14x2 : oneGroup codes14 14 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr14x3 : oneGroup codes14 14 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr14x4 : oneGroup codes14 14 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr14x5 : oneGroup codes14 14 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr14x6 : oneGroup codes14 14 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr14x7 : oneGroup codes14 14 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr14x8 : oneGroup codes14 14 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr14x9 : oneGroup codes14 14 5 addresses V4.Data.seq 9
theorem V4.Data.y14g0 : inspectGroups codes14 14 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr14x0,inspectGroups]
  rfl
theorem V4.Data.y14g1 : inspectGroups codes14 14 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr14x1,y14g0]
  rfl
theorem V4.Data.y14g2 : inspectGroups codes14 14 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr14x2,y14g1]
  rfl
theorem V4.Data.y14g3 : inspectGroups codes14 14 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr14x3,y14g2]
  rfl
theorem V4.Data.y14g4 : inspectGroups codes14 14 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr14x4,y14g3]
  rfl
theorem V4.Data.y14g5 : inspectGroups codes14 14 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr14x5,y14g4]
  rfl
theorem V4.Data.y14g6 : inspectGroups codes14 14 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr14x6,y14g5]
  rfl
theorem V4.Data.y14g7 : inspectGroups codes14 14 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr14x7,y14g6]
  rfl
theorem V4.Data.y14g8 : inspectGroups codes14 14 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr14x8,y14g7]
  rfl
theorem V4.Data.y14g9 : inspectGroups codes14 14 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr14x9,y14g8]
  rfl

