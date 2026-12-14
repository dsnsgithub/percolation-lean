import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags19
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes19 (j : Nat) : Tags := [tag608,tag609,tag610,tag611,tag612,tag613,tag614,tag615,tag616,tag617,tag618,tag619,tag620,tag621,tag622,tag623,tag624,tag625,tag626,tag627,tag628,tag629,tag630,tag631,tag632,tag633,tag634,tag635,tag636,tag637,tag638,tag639].getD j zeroTags
#kernel_true V4.Data.yr19x0 : oneGroup codes19 19 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr19x1 : oneGroup codes19 19 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr19x2 : oneGroup codes19 19 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr19x3 : oneGroup codes19 19 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr19x4 : oneGroup codes19 19 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr19x5 : oneGroup codes19 19 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr19x6 : oneGroup codes19 19 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr19x7 : oneGroup codes19 19 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr19x8 : oneGroup codes19 19 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr19x9 : oneGroup codes19 19 5 addresses V4.Data.seq 9
theorem V4.Data.y19g0 : inspectGroups codes19 19 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr19x0,inspectGroups]
  rfl
theorem V4.Data.y19g1 : inspectGroups codes19 19 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr19x1,y19g0]
  rfl
theorem V4.Data.y19g2 : inspectGroups codes19 19 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr19x2,y19g1]
  rfl
theorem V4.Data.y19g3 : inspectGroups codes19 19 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr19x3,y19g2]
  rfl
theorem V4.Data.y19g4 : inspectGroups codes19 19 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr19x4,y19g3]
  rfl
theorem V4.Data.y19g5 : inspectGroups codes19 19 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr19x5,y19g4]
  rfl
theorem V4.Data.y19g6 : inspectGroups codes19 19 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr19x6,y19g5]
  rfl
theorem V4.Data.y19g7 : inspectGroups codes19 19 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr19x7,y19g6]
  rfl
theorem V4.Data.y19g8 : inspectGroups codes19 19 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr19x8,y19g7]
  rfl
theorem V4.Data.y19g9 : inspectGroups codes19 19 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr19x9,y19g8]
  rfl

