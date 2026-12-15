import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags24
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes24 (j : Nat) : Tags := [tag768,tag769,tag770,tag771,tag772,tag773,tag774,tag775,tag776,tag777,tag778,tag779,tag780,tag781,tag782,tag783,tag784,tag785,tag786,tag787,tag788,tag789,tag790,tag791,tag792,tag793,tag794,tag795,tag796,tag797,tag798,tag799].getD j zeroTags
#kernel_true V4.Data.yr24x0 : oneGroup codes24 24 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr24x1 : oneGroup codes24 24 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr24x2 : oneGroup codes24 24 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr24x3 : oneGroup codes24 24 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr24x4 : oneGroup codes24 24 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr24x5 : oneGroup codes24 24 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr24x6 : oneGroup codes24 24 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr24x7 : oneGroup codes24 24 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr24x8 : oneGroup codes24 24 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr24x9 : oneGroup codes24 24 5 addresses V4.Data.seq 9
theorem V4.Data.y24g0 : inspectGroups codes24 24 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr24x0,inspectGroups]
  rfl
theorem V4.Data.y24g1 : inspectGroups codes24 24 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr24x1,y24g0]
  rfl
theorem V4.Data.y24g2 : inspectGroups codes24 24 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr24x2,y24g1]
  rfl
theorem V4.Data.y24g3 : inspectGroups codes24 24 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr24x3,y24g2]
  rfl
theorem V4.Data.y24g4 : inspectGroups codes24 24 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr24x4,y24g3]
  rfl
theorem V4.Data.y24g5 : inspectGroups codes24 24 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr24x5,y24g4]
  rfl
theorem V4.Data.y24g6 : inspectGroups codes24 24 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr24x6,y24g5]
  rfl
theorem V4.Data.y24g7 : inspectGroups codes24 24 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr24x7,y24g6]
  rfl
theorem V4.Data.y24g8 : inspectGroups codes24 24 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr24x8,y24g7]
  rfl
theorem V4.Data.y24g9 : inspectGroups codes24 24 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr24x9,y24g8]
  rfl

