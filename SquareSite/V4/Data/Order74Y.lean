import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags74
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes74 (j : Nat) : Tags := [tag2368,tag2369,tag2370,tag2371,tag2372,tag2373,tag2374,tag2375,tag2376,tag2377,tag2378,tag2379,tag2380,tag2381,tag2382,tag2383,tag2384,tag2385,tag2386,tag2387,tag2388,tag2389,tag2390,tag2391,tag2392,tag2393,tag2394,tag2395,tag2396,tag2397,tag2398,tag2399].getD j zeroTags
#kernel_true V4.Data.yr74x0 : oneGroup codes74 74 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr74x1 : oneGroup codes74 74 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr74x2 : oneGroup codes74 74 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr74x3 : oneGroup codes74 74 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr74x4 : oneGroup codes74 74 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr74x5 : oneGroup codes74 74 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr74x6 : oneGroup codes74 74 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr74x7 : oneGroup codes74 74 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr74x8 : oneGroup codes74 74 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr74x9 : oneGroup codes74 74 5 addresses V4.Data.seq 9
theorem V4.Data.y74g0 : inspectGroups codes74 74 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr74x0,inspectGroups]
  rfl
theorem V4.Data.y74g1 : inspectGroups codes74 74 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr74x1,y74g0]
  rfl
theorem V4.Data.y74g2 : inspectGroups codes74 74 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr74x2,y74g1]
  rfl
theorem V4.Data.y74g3 : inspectGroups codes74 74 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr74x3,y74g2]
  rfl
theorem V4.Data.y74g4 : inspectGroups codes74 74 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr74x4,y74g3]
  rfl
theorem V4.Data.y74g5 : inspectGroups codes74 74 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr74x5,y74g4]
  rfl
theorem V4.Data.y74g6 : inspectGroups codes74 74 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr74x6,y74g5]
  rfl
theorem V4.Data.y74g7 : inspectGroups codes74 74 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr74x7,y74g6]
  rfl
theorem V4.Data.y74g8 : inspectGroups codes74 74 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr74x8,y74g7]
  rfl
theorem V4.Data.y74g9 : inspectGroups codes74 74 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr74x9,y74g8]
  rfl

