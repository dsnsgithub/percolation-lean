import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags7
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes7 (j : Nat) : Tags := [tag224,tag225,tag226,tag227,tag228,tag229,tag230,tag231,tag232,tag233,tag234,tag235,tag236,tag237,tag238,tag239,tag240,tag241,tag242,tag243,tag244,tag245,tag246,tag247,tag248,tag249,tag250,tag251,tag252,tag253,tag254,tag255].getD j zeroTags
#kernel_true V4.Data.yr7x0 : oneGroup codes7 7 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr7x1 : oneGroup codes7 7 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr7x2 : oneGroup codes7 7 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr7x3 : oneGroup codes7 7 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr7x4 : oneGroup codes7 7 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr7x5 : oneGroup codes7 7 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr7x6 : oneGroup codes7 7 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr7x7 : oneGroup codes7 7 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr7x8 : oneGroup codes7 7 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr7x9 : oneGroup codes7 7 5 addresses V4.Data.seq 9
theorem V4.Data.y7g0 : inspectGroups codes7 7 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr7x0,inspectGroups]
  rfl
theorem V4.Data.y7g1 : inspectGroups codes7 7 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr7x1,y7g0]
  rfl
theorem V4.Data.y7g2 : inspectGroups codes7 7 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr7x2,y7g1]
  rfl
theorem V4.Data.y7g3 : inspectGroups codes7 7 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr7x3,y7g2]
  rfl
theorem V4.Data.y7g4 : inspectGroups codes7 7 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr7x4,y7g3]
  rfl
theorem V4.Data.y7g5 : inspectGroups codes7 7 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr7x5,y7g4]
  rfl
theorem V4.Data.y7g6 : inspectGroups codes7 7 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr7x6,y7g5]
  rfl
theorem V4.Data.y7g7 : inspectGroups codes7 7 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr7x7,y7g6]
  rfl
theorem V4.Data.y7g8 : inspectGroups codes7 7 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr7x8,y7g7]
  rfl
theorem V4.Data.y7g9 : inspectGroups codes7 7 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr7x9,y7g8]
  rfl

