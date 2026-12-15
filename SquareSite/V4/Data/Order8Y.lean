import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags8
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes8 (j : Nat) : Tags := [tag256,tag257,tag258,tag259,tag260,tag261,tag262,tag263,tag264,tag265,tag266,tag267,tag268,tag269,tag270,tag271,tag272,tag273,tag274,tag275,tag276,tag277,tag278,tag279,tag280,tag281,tag282,tag283,tag284,tag285,tag286,tag287].getD j zeroTags
#kernel_true V4.Data.yr8x0 : oneGroup codes8 8 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr8x1 : oneGroup codes8 8 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr8x2 : oneGroup codes8 8 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr8x3 : oneGroup codes8 8 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr8x4 : oneGroup codes8 8 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr8x5 : oneGroup codes8 8 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr8x6 : oneGroup codes8 8 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr8x7 : oneGroup codes8 8 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr8x8 : oneGroup codes8 8 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr8x9 : oneGroup codes8 8 5 addresses V4.Data.seq 9
theorem V4.Data.y8g0 : inspectGroups codes8 8 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr8x0,inspectGroups]
  rfl
theorem V4.Data.y8g1 : inspectGroups codes8 8 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr8x1,y8g0]
  rfl
theorem V4.Data.y8g2 : inspectGroups codes8 8 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr8x2,y8g1]
  rfl
theorem V4.Data.y8g3 : inspectGroups codes8 8 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr8x3,y8g2]
  rfl
theorem V4.Data.y8g4 : inspectGroups codes8 8 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr8x4,y8g3]
  rfl
theorem V4.Data.y8g5 : inspectGroups codes8 8 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr8x5,y8g4]
  rfl
theorem V4.Data.y8g6 : inspectGroups codes8 8 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr8x6,y8g5]
  rfl
theorem V4.Data.y8g7 : inspectGroups codes8 8 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr8x7,y8g6]
  rfl
theorem V4.Data.y8g8 : inspectGroups codes8 8 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr8x8,y8g7]
  rfl
theorem V4.Data.y8g9 : inspectGroups codes8 8 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr8x9,y8g8]
  rfl

