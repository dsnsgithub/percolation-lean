import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags9
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes9 (j : Nat) : Tags := [tag288,tag289,tag290,tag291,tag292,tag293,tag294,tag295,tag296,tag297,tag298,tag299,tag300,tag301,tag302,tag303,tag304,tag305,tag306,tag307,tag308,tag309,tag310,tag311,tag312,tag313,tag314,tag315,tag316,tag317,tag318,tag319].getD j zeroTags
#kernel_true V4.Data.yr9x0 : oneGroup codes9 9 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr9x1 : oneGroup codes9 9 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr9x2 : oneGroup codes9 9 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr9x3 : oneGroup codes9 9 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr9x4 : oneGroup codes9 9 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr9x5 : oneGroup codes9 9 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr9x6 : oneGroup codes9 9 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr9x7 : oneGroup codes9 9 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr9x8 : oneGroup codes9 9 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr9x9 : oneGroup codes9 9 5 addresses V4.Data.seq 9
theorem V4.Data.y9g0 : inspectGroups codes9 9 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr9x0,inspectGroups]
  rfl
theorem V4.Data.y9g1 : inspectGroups codes9 9 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr9x1,y9g0]
  rfl
theorem V4.Data.y9g2 : inspectGroups codes9 9 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr9x2,y9g1]
  rfl
theorem V4.Data.y9g3 : inspectGroups codes9 9 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr9x3,y9g2]
  rfl
theorem V4.Data.y9g4 : inspectGroups codes9 9 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr9x4,y9g3]
  rfl
theorem V4.Data.y9g5 : inspectGroups codes9 9 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr9x5,y9g4]
  rfl
theorem V4.Data.y9g6 : inspectGroups codes9 9 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr9x6,y9g5]
  rfl
theorem V4.Data.y9g7 : inspectGroups codes9 9 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr9x7,y9g6]
  rfl
theorem V4.Data.y9g8 : inspectGroups codes9 9 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr9x8,y9g7]
  rfl
theorem V4.Data.y9g9 : inspectGroups codes9 9 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr9x9,y9g8]
  rfl

