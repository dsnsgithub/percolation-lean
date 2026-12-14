import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags77
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes77 (j : Nat) : Tags := [tag2464,tag2465,tag2466,tag2467,tag2468,tag2469,tag2470,tag2471,tag2472,tag2473,tag2474,tag2475,tag2476,tag2477,tag2478,tag2479,tag2480,tag2481,tag2482,tag2483,tag2484,tag2485,tag2486,tag2487,tag2488,tag2489,tag2490,tag2491,tag2492,tag2493,tag2494,tag2495].getD j zeroTags
#kernel_true V4.Data.yr77x0 : oneGroup codes77 77 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr77x1 : oneGroup codes77 77 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr77x2 : oneGroup codes77 77 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr77x3 : oneGroup codes77 77 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr77x4 : oneGroup codes77 77 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr77x5 : oneGroup codes77 77 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr77x6 : oneGroup codes77 77 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr77x7 : oneGroup codes77 77 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr77x8 : oneGroup codes77 77 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr77x9 : oneGroup codes77 77 5 addresses V4.Data.seq 9
theorem V4.Data.y77g0 : inspectGroups codes77 77 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr77x0,inspectGroups]
  rfl
theorem V4.Data.y77g1 : inspectGroups codes77 77 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr77x1,y77g0]
  rfl
theorem V4.Data.y77g2 : inspectGroups codes77 77 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr77x2,y77g1]
  rfl
theorem V4.Data.y77g3 : inspectGroups codes77 77 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr77x3,y77g2]
  rfl
theorem V4.Data.y77g4 : inspectGroups codes77 77 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr77x4,y77g3]
  rfl
theorem V4.Data.y77g5 : inspectGroups codes77 77 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr77x5,y77g4]
  rfl
theorem V4.Data.y77g6 : inspectGroups codes77 77 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr77x6,y77g5]
  rfl
theorem V4.Data.y77g7 : inspectGroups codes77 77 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr77x7,y77g6]
  rfl
theorem V4.Data.y77g8 : inspectGroups codes77 77 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr77x8,y77g7]
  rfl
theorem V4.Data.y77g9 : inspectGroups codes77 77 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr77x9,y77g8]
  rfl

