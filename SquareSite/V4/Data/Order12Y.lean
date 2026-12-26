import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes12 (j : Nat) : Tags := [tag384,tag385,tag386,tag387,tag388,tag389,tag390,tag391,tag392,tag393,tag394,tag395,tag396,tag397,tag398,tag399,tag400,tag401,tag402,tag403,tag404,tag405,tag406,tag407,tag408,tag409,tag410,tag411,tag412,tag413,tag414,tag415].getD j zeroTags
#kernel_true V4.Data.yr12x0 : oneGroup codes12 12 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr12x1 : oneGroup codes12 12 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr12x2 : oneGroup codes12 12 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr12x3 : oneGroup codes12 12 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr12x4 : oneGroup codes12 12 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr12x5 : oneGroup codes12 12 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr12x6 : oneGroup codes12 12 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr12x7 : oneGroup codes12 12 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr12x8 : oneGroup codes12 12 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr12x9 : oneGroup codes12 12 5 addresses V4.Data.seq 9
theorem V4.Data.y12g0 : inspectGroups codes12 12 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr12x0,inspectGroups]
  rfl
theorem V4.Data.y12g1 : inspectGroups codes12 12 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr12x1,y12g0]
  rfl
theorem V4.Data.y12g2 : inspectGroups codes12 12 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr12x2,y12g1]
  rfl
theorem V4.Data.y12g3 : inspectGroups codes12 12 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr12x3,y12g2]
  rfl
theorem V4.Data.y12g4 : inspectGroups codes12 12 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr12x4,y12g3]
  rfl
theorem V4.Data.y12g5 : inspectGroups codes12 12 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr12x5,y12g4]
  rfl
theorem V4.Data.y12g6 : inspectGroups codes12 12 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr12x6,y12g5]
  rfl
theorem V4.Data.y12g7 : inspectGroups codes12 12 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr12x7,y12g6]
  rfl
theorem V4.Data.y12g8 : inspectGroups codes12 12 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr12x8,y12g7]
  rfl
theorem V4.Data.y12g9 : inspectGroups codes12 12 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr12x9,y12g8]
  rfl

