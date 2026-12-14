import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags17
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes17 (j : Nat) : Tags := [tag544,tag545,tag546,tag547,tag548,tag549,tag550,tag551,tag552,tag553,tag554,tag555,tag556,tag557,tag558,tag559,tag560,tag561,tag562,tag563,tag564,tag565,tag566,tag567,tag568,tag569,tag570,tag571,tag572,tag573,tag574,tag575].getD j zeroTags
#kernel_true V4.Data.yr17x0 : oneGroup codes17 17 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr17x1 : oneGroup codes17 17 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr17x2 : oneGroup codes17 17 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr17x3 : oneGroup codes17 17 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr17x4 : oneGroup codes17 17 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr17x5 : oneGroup codes17 17 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr17x6 : oneGroup codes17 17 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr17x7 : oneGroup codes17 17 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr17x8 : oneGroup codes17 17 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr17x9 : oneGroup codes17 17 5 addresses V4.Data.seq 9
theorem V4.Data.y17g0 : inspectGroups codes17 17 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr17x0,inspectGroups]
  rfl
theorem V4.Data.y17g1 : inspectGroups codes17 17 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr17x1,y17g0]
  rfl
theorem V4.Data.y17g2 : inspectGroups codes17 17 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr17x2,y17g1]
  rfl
theorem V4.Data.y17g3 : inspectGroups codes17 17 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr17x3,y17g2]
  rfl
theorem V4.Data.y17g4 : inspectGroups codes17 17 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr17x4,y17g3]
  rfl
theorem V4.Data.y17g5 : inspectGroups codes17 17 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr17x5,y17g4]
  rfl
theorem V4.Data.y17g6 : inspectGroups codes17 17 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr17x6,y17g5]
  rfl
theorem V4.Data.y17g7 : inspectGroups codes17 17 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr17x7,y17g6]
  rfl
theorem V4.Data.y17g8 : inspectGroups codes17 17 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr17x8,y17g7]
  rfl
theorem V4.Data.y17g9 : inspectGroups codes17 17 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr17x9,y17g8]
  rfl

