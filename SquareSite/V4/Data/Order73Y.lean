import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags73
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes73 (j : Nat) : Tags := [tag2336,tag2337,tag2338,tag2339,tag2340,tag2341,tag2342,tag2343,tag2344,tag2345,tag2346,tag2347,tag2348,tag2349,tag2350,tag2351,tag2352,tag2353,tag2354,tag2355,tag2356,tag2357,tag2358,tag2359,tag2360,tag2361,tag2362,tag2363,tag2364,tag2365,tag2366,tag2367].getD j zeroTags
#kernel_true V4.Data.yr73x0 : oneGroup codes73 73 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr73x1 : oneGroup codes73 73 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr73x2 : oneGroup codes73 73 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr73x3 : oneGroup codes73 73 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr73x4 : oneGroup codes73 73 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr73x5 : oneGroup codes73 73 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr73x6 : oneGroup codes73 73 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr73x7 : oneGroup codes73 73 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr73x8 : oneGroup codes73 73 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr73x9 : oneGroup codes73 73 5 addresses V4.Data.seq 9
theorem V4.Data.y73g0 : inspectGroups codes73 73 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr73x0,inspectGroups]
  rfl
theorem V4.Data.y73g1 : inspectGroups codes73 73 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr73x1,y73g0]
  rfl
theorem V4.Data.y73g2 : inspectGroups codes73 73 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr73x2,y73g1]
  rfl
theorem V4.Data.y73g3 : inspectGroups codes73 73 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr73x3,y73g2]
  rfl
theorem V4.Data.y73g4 : inspectGroups codes73 73 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr73x4,y73g3]
  rfl
theorem V4.Data.y73g5 : inspectGroups codes73 73 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr73x5,y73g4]
  rfl
theorem V4.Data.y73g6 : inspectGroups codes73 73 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr73x6,y73g5]
  rfl
theorem V4.Data.y73g7 : inspectGroups codes73 73 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr73x7,y73g6]
  rfl
theorem V4.Data.y73g8 : inspectGroups codes73 73 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr73x8,y73g7]
  rfl
theorem V4.Data.y73g9 : inspectGroups codes73 73 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr73x9,y73g8]
  rfl

