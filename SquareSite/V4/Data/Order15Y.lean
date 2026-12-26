import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags15
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes15 (j : Nat) : Tags := [tag480,tag481,tag482,tag483,tag484,tag485,tag486,tag487,tag488,tag489,tag490,tag491,tag492,tag493,tag494,tag495,tag496,tag497,tag498,tag499,tag500,tag501,tag502,tag503,tag504,tag505,tag506,tag507,tag508,tag509,tag510,tag511].getD j zeroTags
#kernel_true V4.Data.yr15x0 : oneGroup codes15 15 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr15x1 : oneGroup codes15 15 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr15x2 : oneGroup codes15 15 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr15x3 : oneGroup codes15 15 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr15x4 : oneGroup codes15 15 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr15x5 : oneGroup codes15 15 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr15x6 : oneGroup codes15 15 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr15x7 : oneGroup codes15 15 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr15x8 : oneGroup codes15 15 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr15x9 : oneGroup codes15 15 5 addresses V4.Data.seq 9
theorem V4.Data.y15g0 : inspectGroups codes15 15 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr15x0,inspectGroups]
  rfl
theorem V4.Data.y15g1 : inspectGroups codes15 15 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr15x1,y15g0]
  rfl
theorem V4.Data.y15g2 : inspectGroups codes15 15 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr15x2,y15g1]
  rfl
theorem V4.Data.y15g3 : inspectGroups codes15 15 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr15x3,y15g2]
  rfl
theorem V4.Data.y15g4 : inspectGroups codes15 15 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr15x4,y15g3]
  rfl
theorem V4.Data.y15g5 : inspectGroups codes15 15 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr15x5,y15g4]
  rfl
theorem V4.Data.y15g6 : inspectGroups codes15 15 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr15x6,y15g5]
  rfl
theorem V4.Data.y15g7 : inspectGroups codes15 15 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr15x7,y15g6]
  rfl
theorem V4.Data.y15g8 : inspectGroups codes15 15 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr15x8,y15g7]
  rfl
theorem V4.Data.y15g9 : inspectGroups codes15 15 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr15x9,y15g8]
  rfl

