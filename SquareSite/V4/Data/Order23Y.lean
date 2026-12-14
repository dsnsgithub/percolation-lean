import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags23
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes23 (j : Nat) : Tags := [tag736,tag737,tag738,tag739,tag740,tag741,tag742,tag743,tag744,tag745,tag746,tag747,tag748,tag749,tag750,tag751,tag752,tag753,tag754,tag755,tag756,tag757,tag758,tag759,tag760,tag761,tag762,tag763,tag764,tag765,tag766,tag767].getD j zeroTags
#kernel_true V4.Data.yr23x0 : oneGroup codes23 23 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr23x1 : oneGroup codes23 23 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr23x2 : oneGroup codes23 23 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr23x3 : oneGroup codes23 23 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr23x4 : oneGroup codes23 23 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr23x5 : oneGroup codes23 23 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr23x6 : oneGroup codes23 23 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr23x7 : oneGroup codes23 23 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr23x8 : oneGroup codes23 23 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr23x9 : oneGroup codes23 23 5 addresses V4.Data.seq 9
theorem V4.Data.y23g0 : inspectGroups codes23 23 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr23x0,inspectGroups]
  rfl
theorem V4.Data.y23g1 : inspectGroups codes23 23 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr23x1,y23g0]
  rfl
theorem V4.Data.y23g2 : inspectGroups codes23 23 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr23x2,y23g1]
  rfl
theorem V4.Data.y23g3 : inspectGroups codes23 23 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr23x3,y23g2]
  rfl
theorem V4.Data.y23g4 : inspectGroups codes23 23 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr23x4,y23g3]
  rfl
theorem V4.Data.y23g5 : inspectGroups codes23 23 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr23x5,y23g4]
  rfl
theorem V4.Data.y23g6 : inspectGroups codes23 23 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr23x6,y23g5]
  rfl
theorem V4.Data.y23g7 : inspectGroups codes23 23 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr23x7,y23g6]
  rfl
theorem V4.Data.y23g8 : inspectGroups codes23 23 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr23x8,y23g7]
  rfl
theorem V4.Data.y23g9 : inspectGroups codes23 23 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr23x9,y23g8]
  rfl

