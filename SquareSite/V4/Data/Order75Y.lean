import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags75
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes75 (j : Nat) : Tags := [tag2400,tag2401,tag2402,tag2403,tag2404,tag2405,tag2406,tag2407,tag2408,tag2409,tag2410,tag2411,tag2412,tag2413,tag2414,tag2415,tag2416,tag2417,tag2418,tag2419,tag2420,tag2421,tag2422,tag2423,tag2424,tag2425,tag2426,tag2427,tag2428,tag2429,tag2430,tag2431].getD j zeroTags
#kernel_true V4.Data.yr75x0 : oneGroup codes75 75 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr75x1 : oneGroup codes75 75 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr75x2 : oneGroup codes75 75 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr75x3 : oneGroup codes75 75 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr75x4 : oneGroup codes75 75 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr75x5 : oneGroup codes75 75 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr75x6 : oneGroup codes75 75 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr75x7 : oneGroup codes75 75 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr75x8 : oneGroup codes75 75 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr75x9 : oneGroup codes75 75 5 addresses V4.Data.seq 9
theorem V4.Data.y75g0 : inspectGroups codes75 75 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr75x0,inspectGroups]
  rfl
theorem V4.Data.y75g1 : inspectGroups codes75 75 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr75x1,y75g0]
  rfl
theorem V4.Data.y75g2 : inspectGroups codes75 75 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr75x2,y75g1]
  rfl
theorem V4.Data.y75g3 : inspectGroups codes75 75 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr75x3,y75g2]
  rfl
theorem V4.Data.y75g4 : inspectGroups codes75 75 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr75x4,y75g3]
  rfl
theorem V4.Data.y75g5 : inspectGroups codes75 75 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr75x5,y75g4]
  rfl
theorem V4.Data.y75g6 : inspectGroups codes75 75 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr75x6,y75g5]
  rfl
theorem V4.Data.y75g7 : inspectGroups codes75 75 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr75x7,y75g6]
  rfl
theorem V4.Data.y75g8 : inspectGroups codes75 75 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr75x8,y75g7]
  rfl
theorem V4.Data.y75g9 : inspectGroups codes75 75 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr75x9,y75g8]
  rfl

