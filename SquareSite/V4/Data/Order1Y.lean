import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes1 (j : Nat) : Tags := [tag32,tag33,tag34,tag35,tag36,tag37,tag38,tag39,tag40,tag41,tag42,tag43,tag44,tag45,tag46,tag47,tag48,tag49,tag50,tag51,tag52,tag53,tag54,tag55,tag56,tag57,tag58,tag59,tag60,tag61,tag62,tag63].getD j zeroTags
#kernel_true V4.Data.yr1x0 : oneGroup codes1 1 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr1x1 : oneGroup codes1 1 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr1x2 : oneGroup codes1 1 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr1x3 : oneGroup codes1 1 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr1x4 : oneGroup codes1 1 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr1x5 : oneGroup codes1 1 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr1x6 : oneGroup codes1 1 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr1x7 : oneGroup codes1 1 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr1x8 : oneGroup codes1 1 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr1x9 : oneGroup codes1 1 5 addresses V4.Data.seq 9
theorem V4.Data.y1g0 : inspectGroups codes1 1 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr1x0,inspectGroups]
  rfl
theorem V4.Data.y1g1 : inspectGroups codes1 1 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr1x1,y1g0]
  rfl
theorem V4.Data.y1g2 : inspectGroups codes1 1 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr1x2,y1g1]
  rfl
theorem V4.Data.y1g3 : inspectGroups codes1 1 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr1x3,y1g2]
  rfl
theorem V4.Data.y1g4 : inspectGroups codes1 1 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr1x4,y1g3]
  rfl
theorem V4.Data.y1g5 : inspectGroups codes1 1 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr1x5,y1g4]
  rfl
theorem V4.Data.y1g6 : inspectGroups codes1 1 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr1x6,y1g5]
  rfl
theorem V4.Data.y1g7 : inspectGroups codes1 1 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr1x7,y1g6]
  rfl
theorem V4.Data.y1g8 : inspectGroups codes1 1 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr1x8,y1g7]
  rfl
theorem V4.Data.y1g9 : inspectGroups codes1 1 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr1x9,y1g8]
  rfl

