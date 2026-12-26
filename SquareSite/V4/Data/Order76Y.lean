import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags76
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes76 (j : Nat) : Tags := [tag2432,tag2433,tag2434,tag2435,tag2436,tag2437,tag2438,tag2439,tag2440,tag2441,tag2442,tag2443,tag2444,tag2445,tag2446,tag2447,tag2448,tag2449,tag2450,tag2451,tag2452,tag2453,tag2454,tag2455,tag2456,tag2457,tag2458,tag2459,tag2460,tag2461,tag2462,tag2463].getD j zeroTags
#kernel_true V4.Data.yr76x0 : oneGroup codes76 76 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr76x1 : oneGroup codes76 76 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr76x2 : oneGroup codes76 76 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr76x3 : oneGroup codes76 76 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr76x4 : oneGroup codes76 76 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr76x5 : oneGroup codes76 76 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr76x6 : oneGroup codes76 76 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr76x7 : oneGroup codes76 76 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr76x8 : oneGroup codes76 76 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr76x9 : oneGroup codes76 76 5 addresses V4.Data.seq 9
theorem V4.Data.y76g0 : inspectGroups codes76 76 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr76x0,inspectGroups]
  rfl
theorem V4.Data.y76g1 : inspectGroups codes76 76 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr76x1,y76g0]
  rfl
theorem V4.Data.y76g2 : inspectGroups codes76 76 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr76x2,y76g1]
  rfl
theorem V4.Data.y76g3 : inspectGroups codes76 76 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr76x3,y76g2]
  rfl
theorem V4.Data.y76g4 : inspectGroups codes76 76 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr76x4,y76g3]
  rfl
theorem V4.Data.y76g5 : inspectGroups codes76 76 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr76x5,y76g4]
  rfl
theorem V4.Data.y76g6 : inspectGroups codes76 76 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr76x6,y76g5]
  rfl
theorem V4.Data.y76g7 : inspectGroups codes76 76 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr76x7,y76g6]
  rfl
theorem V4.Data.y76g8 : inspectGroups codes76 76 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr76x8,y76g7]
  rfl
theorem V4.Data.y76g9 : inspectGroups codes76 76 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr76x9,y76g8]
  rfl

