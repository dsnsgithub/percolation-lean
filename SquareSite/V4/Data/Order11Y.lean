import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags11
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes11 (j : Nat) : Tags := [tag352,tag353,tag354,tag355,tag356,tag357,tag358,tag359,tag360,tag361,tag362,tag363,tag364,tag365,tag366,tag367,tag368,tag369,tag370,tag371,tag372,tag373,tag374,tag375,tag376,tag377,tag378,tag379,tag380,tag381,tag382,tag383].getD j zeroTags
#kernel_true V4.Data.yr11x0 : oneGroup codes11 11 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr11x1 : oneGroup codes11 11 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr11x2 : oneGroup codes11 11 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr11x3 : oneGroup codes11 11 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr11x4 : oneGroup codes11 11 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr11x5 : oneGroup codes11 11 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr11x6 : oneGroup codes11 11 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr11x7 : oneGroup codes11 11 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr11x8 : oneGroup codes11 11 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr11x9 : oneGroup codes11 11 5 addresses V4.Data.seq 9
theorem V4.Data.y11g0 : inspectGroups codes11 11 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr11x0,inspectGroups]
  rfl
theorem V4.Data.y11g1 : inspectGroups codes11 11 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr11x1,y11g0]
  rfl
theorem V4.Data.y11g2 : inspectGroups codes11 11 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr11x2,y11g1]
  rfl
theorem V4.Data.y11g3 : inspectGroups codes11 11 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr11x3,y11g2]
  rfl
theorem V4.Data.y11g4 : inspectGroups codes11 11 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr11x4,y11g3]
  rfl
theorem V4.Data.y11g5 : inspectGroups codes11 11 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr11x5,y11g4]
  rfl
theorem V4.Data.y11g6 : inspectGroups codes11 11 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr11x6,y11g5]
  rfl
theorem V4.Data.y11g7 : inspectGroups codes11 11 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr11x7,y11g6]
  rfl
theorem V4.Data.y11g8 : inspectGroups codes11 11 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr11x8,y11g7]
  rfl
theorem V4.Data.y11g9 : inspectGroups codes11 11 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr11x9,y11g8]
  rfl

