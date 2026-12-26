import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags90
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes90 (j : Nat) : Tags := [tag2880,tag2881,tag2882,tag2883,tag2884,tag2885,tag2886,tag2887,tag2888,tag2889,tag2890,tag2891,tag2892,tag2893,tag2894,tag2895,tag2896,tag2897,tag2898,tag2899,tag2900,tag2901,tag2902,tag2903,tag2904,tag2905,tag2906,tag2907,tag2908,tag2909,tag2910,tag2911].getD j zeroTags
#kernel_true V4.Data.yr90x0 : oneGroup codes90 90 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr90x1 : oneGroup codes90 90 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr90x2 : oneGroup codes90 90 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr90x3 : oneGroup codes90 90 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr90x4 : oneGroup codes90 90 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr90x5 : oneGroup codes90 90 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr90x6 : oneGroup codes90 90 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr90x7 : oneGroup codes90 90 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr90x8 : oneGroup codes90 90 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr90x9 : oneGroup codes90 90 5 addresses V4.Data.seq 9
theorem V4.Data.y90g0 : inspectGroups codes90 90 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr90x0,inspectGroups]
  rfl
theorem V4.Data.y90g1 : inspectGroups codes90 90 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr90x1,y90g0]
  rfl
theorem V4.Data.y90g2 : inspectGroups codes90 90 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr90x2,y90g1]
  rfl
theorem V4.Data.y90g3 : inspectGroups codes90 90 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr90x3,y90g2]
  rfl
theorem V4.Data.y90g4 : inspectGroups codes90 90 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr90x4,y90g3]
  rfl
theorem V4.Data.y90g5 : inspectGroups codes90 90 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr90x5,y90g4]
  rfl
theorem V4.Data.y90g6 : inspectGroups codes90 90 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr90x6,y90g5]
  rfl
theorem V4.Data.y90g7 : inspectGroups codes90 90 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr90x7,y90g6]
  rfl
theorem V4.Data.y90g8 : inspectGroups codes90 90 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr90x8,y90g7]
  rfl
theorem V4.Data.y90g9 : inspectGroups codes90 90 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr90x9,y90g8]
  rfl

