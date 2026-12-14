import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes4 (j : Nat) : Tags := [tag128,tag129,tag130,tag131,tag132,tag133,tag134,tag135,tag136,tag137,tag138,tag139,tag140,tag141,tag142,tag143,tag144,tag145,tag146,tag147,tag148,tag149,tag150,tag151,tag152,tag153,tag154,tag155,tag156,tag157,tag158,tag159].getD j zeroTags
#kernel_true V4.Data.yr4x0 : oneGroup codes4 4 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr4x1 : oneGroup codes4 4 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr4x2 : oneGroup codes4 4 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr4x3 : oneGroup codes4 4 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr4x4 : oneGroup codes4 4 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr4x5 : oneGroup codes4 4 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr4x6 : oneGroup codes4 4 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr4x7 : oneGroup codes4 4 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr4x8 : oneGroup codes4 4 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr4x9 : oneGroup codes4 4 5 addresses V4.Data.seq 9
theorem V4.Data.y4g0 : inspectGroups codes4 4 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr4x0,inspectGroups]
  rfl
theorem V4.Data.y4g1 : inspectGroups codes4 4 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr4x1,y4g0]
  rfl
theorem V4.Data.y4g2 : inspectGroups codes4 4 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr4x2,y4g1]
  rfl
theorem V4.Data.y4g3 : inspectGroups codes4 4 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr4x3,y4g2]
  rfl
theorem V4.Data.y4g4 : inspectGroups codes4 4 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr4x4,y4g3]
  rfl
theorem V4.Data.y4g5 : inspectGroups codes4 4 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr4x5,y4g4]
  rfl
theorem V4.Data.y4g6 : inspectGroups codes4 4 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr4x6,y4g5]
  rfl
theorem V4.Data.y4g7 : inspectGroups codes4 4 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr4x7,y4g6]
  rfl
theorem V4.Data.y4g8 : inspectGroups codes4 4 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr4x8,y4g7]
  rfl
theorem V4.Data.y4g9 : inspectGroups codes4 4 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr4x9,y4g8]
  rfl

