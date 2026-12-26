import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags21
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes21 (j : Nat) : Tags := [tag672,tag673,tag674,tag675,tag676,tag677,tag678,tag679,tag680,tag681,tag682,tag683,tag684,tag685,tag686,tag687,tag688,tag689,tag690,tag691,tag692,tag693,tag694,tag695,tag696,tag697,tag698,tag699,tag700,tag701,tag702,tag703].getD j zeroTags
#kernel_true V4.Data.yr21x0 : oneGroup codes21 21 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr21x1 : oneGroup codes21 21 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr21x2 : oneGroup codes21 21 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr21x3 : oneGroup codes21 21 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr21x4 : oneGroup codes21 21 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr21x5 : oneGroup codes21 21 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr21x6 : oneGroup codes21 21 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr21x7 : oneGroup codes21 21 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr21x8 : oneGroup codes21 21 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr21x9 : oneGroup codes21 21 5 addresses V4.Data.seq 9
theorem V4.Data.y21g0 : inspectGroups codes21 21 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr21x0,inspectGroups]
  rfl
theorem V4.Data.y21g1 : inspectGroups codes21 21 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr21x1,y21g0]
  rfl
theorem V4.Data.y21g2 : inspectGroups codes21 21 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr21x2,y21g1]
  rfl
theorem V4.Data.y21g3 : inspectGroups codes21 21 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr21x3,y21g2]
  rfl
theorem V4.Data.y21g4 : inspectGroups codes21 21 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr21x4,y21g3]
  rfl
theorem V4.Data.y21g5 : inspectGroups codes21 21 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr21x5,y21g4]
  rfl
theorem V4.Data.y21g6 : inspectGroups codes21 21 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr21x6,y21g5]
  rfl
theorem V4.Data.y21g7 : inspectGroups codes21 21 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr21x7,y21g6]
  rfl
theorem V4.Data.y21g8 : inspectGroups codes21 21 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr21x8,y21g7]
  rfl
theorem V4.Data.y21g9 : inspectGroups codes21 21 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr21x9,y21g8]
  rfl

