import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags10
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes10 (j : Nat) : Tags := [tag320,tag321,tag322,tag323,tag324,tag325,tag326,tag327,tag328,tag329,tag330,tag331,tag332,tag333,tag334,tag335,tag336,tag337,tag338,tag339,tag340,tag341,tag342,tag343,tag344,tag345,tag346,tag347,tag348,tag349,tag350,tag351].getD j zeroTags
#kernel_true V4.Data.yr10x0 : oneGroup codes10 10 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr10x1 : oneGroup codes10 10 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr10x2 : oneGroup codes10 10 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr10x3 : oneGroup codes10 10 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr10x4 : oneGroup codes10 10 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr10x5 : oneGroup codes10 10 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr10x6 : oneGroup codes10 10 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr10x7 : oneGroup codes10 10 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr10x8 : oneGroup codes10 10 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr10x9 : oneGroup codes10 10 5 addresses V4.Data.seq 9
theorem V4.Data.y10g0 : inspectGroups codes10 10 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr10x0,inspectGroups]
  rfl
theorem V4.Data.y10g1 : inspectGroups codes10 10 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr10x1,y10g0]
  rfl
theorem V4.Data.y10g2 : inspectGroups codes10 10 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr10x2,y10g1]
  rfl
theorem V4.Data.y10g3 : inspectGroups codes10 10 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr10x3,y10g2]
  rfl
theorem V4.Data.y10g4 : inspectGroups codes10 10 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr10x4,y10g3]
  rfl
theorem V4.Data.y10g5 : inspectGroups codes10 10 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr10x5,y10g4]
  rfl
theorem V4.Data.y10g6 : inspectGroups codes10 10 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr10x6,y10g5]
  rfl
theorem V4.Data.y10g7 : inspectGroups codes10 10 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr10x7,y10g6]
  rfl
theorem V4.Data.y10g8 : inspectGroups codes10 10 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr10x8,y10g7]
  rfl
theorem V4.Data.y10g9 : inspectGroups codes10 10 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr10x9,y10g8]
  rfl

