import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags82
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes82 (j : Nat) : Tags := [tag2624,tag2625,tag2626,tag2627,tag2628,tag2629,tag2630,tag2631,tag2632,tag2633,tag2634,tag2635,tag2636,tag2637,tag2638,tag2639,tag2640,tag2641,tag2642,tag2643,tag2644,tag2645,tag2646,tag2647,tag2648,tag2649,tag2650,tag2651,tag2652,tag2653,tag2654,tag2655].getD j zeroTags
#kernel_true V4.Data.yr82x0 : oneGroup codes82 82 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr82x1 : oneGroup codes82 82 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr82x2 : oneGroup codes82 82 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr82x3 : oneGroup codes82 82 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr82x4 : oneGroup codes82 82 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr82x5 : oneGroup codes82 82 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr82x6 : oneGroup codes82 82 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr82x7 : oneGroup codes82 82 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr82x8 : oneGroup codes82 82 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr82x9 : oneGroup codes82 82 5 addresses V4.Data.seq 9
theorem V4.Data.y82g0 : inspectGroups codes82 82 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr82x0,inspectGroups]
  rfl
theorem V4.Data.y82g1 : inspectGroups codes82 82 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr82x1,y82g0]
  rfl
theorem V4.Data.y82g2 : inspectGroups codes82 82 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr82x2,y82g1]
  rfl
theorem V4.Data.y82g3 : inspectGroups codes82 82 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr82x3,y82g2]
  rfl
theorem V4.Data.y82g4 : inspectGroups codes82 82 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr82x4,y82g3]
  rfl
theorem V4.Data.y82g5 : inspectGroups codes82 82 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr82x5,y82g4]
  rfl
theorem V4.Data.y82g6 : inspectGroups codes82 82 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr82x6,y82g5]
  rfl
theorem V4.Data.y82g7 : inspectGroups codes82 82 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr82x7,y82g6]
  rfl
theorem V4.Data.y82g8 : inspectGroups codes82 82 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr82x8,y82g7]
  rfl
theorem V4.Data.y82g9 : inspectGroups codes82 82 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr82x9,y82g8]
  rfl

