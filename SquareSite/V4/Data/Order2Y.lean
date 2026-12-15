import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes2 (j : Nat) : Tags := [tag64,tag65,tag66,tag67,tag68,tag69,tag70,tag71,tag72,tag73,tag74,tag75,tag76,tag77,tag78,tag79,tag80,tag81,tag82,tag83,tag84,tag85,tag86,tag87,tag88,tag89,tag90,tag91,tag92,tag93,tag94,tag95].getD j zeroTags
#kernel_true V4.Data.yr2x0 : oneGroup codes2 2 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr2x1 : oneGroup codes2 2 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr2x2 : oneGroup codes2 2 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr2x3 : oneGroup codes2 2 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr2x4 : oneGroup codes2 2 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr2x5 : oneGroup codes2 2 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr2x6 : oneGroup codes2 2 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr2x7 : oneGroup codes2 2 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr2x8 : oneGroup codes2 2 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr2x9 : oneGroup codes2 2 5 addresses V4.Data.seq 9
theorem V4.Data.y2g0 : inspectGroups codes2 2 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr2x0,inspectGroups]
  rfl
theorem V4.Data.y2g1 : inspectGroups codes2 2 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr2x1,y2g0]
  rfl
theorem V4.Data.y2g2 : inspectGroups codes2 2 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr2x2,y2g1]
  rfl
theorem V4.Data.y2g3 : inspectGroups codes2 2 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr2x3,y2g2]
  rfl
theorem V4.Data.y2g4 : inspectGroups codes2 2 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr2x4,y2g3]
  rfl
theorem V4.Data.y2g5 : inspectGroups codes2 2 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr2x5,y2g4]
  rfl
theorem V4.Data.y2g6 : inspectGroups codes2 2 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr2x6,y2g5]
  rfl
theorem V4.Data.y2g7 : inspectGroups codes2 2 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr2x7,y2g6]
  rfl
theorem V4.Data.y2g8 : inspectGroups codes2 2 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr2x8,y2g7]
  rfl
theorem V4.Data.y2g9 : inspectGroups codes2 2 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr2x9,y2g8]
  rfl

