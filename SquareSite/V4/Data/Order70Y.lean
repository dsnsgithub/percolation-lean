import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags70
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes70 (j : Nat) : Tags := [tag2240,tag2241,tag2242,tag2243,tag2244,tag2245,tag2246,tag2247,tag2248,tag2249,tag2250,tag2251,tag2252,tag2253,tag2254,tag2255,tag2256,tag2257,tag2258,tag2259,tag2260,tag2261,tag2262,tag2263,tag2264,tag2265,tag2266,tag2267,tag2268,tag2269,tag2270,tag2271].getD j zeroTags
#kernel_true V4.Data.yr70x0 : oneGroup codes70 70 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr70x1 : oneGroup codes70 70 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr70x2 : oneGroup codes70 70 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr70x3 : oneGroup codes70 70 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr70x4 : oneGroup codes70 70 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr70x5 : oneGroup codes70 70 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr70x6 : oneGroup codes70 70 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr70x7 : oneGroup codes70 70 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr70x8 : oneGroup codes70 70 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr70x9 : oneGroup codes70 70 5 addresses V4.Data.seq 9
theorem V4.Data.y70g0 : inspectGroups codes70 70 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr70x0,inspectGroups]
  rfl
theorem V4.Data.y70g1 : inspectGroups codes70 70 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr70x1,y70g0]
  rfl
theorem V4.Data.y70g2 : inspectGroups codes70 70 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr70x2,y70g1]
  rfl
theorem V4.Data.y70g3 : inspectGroups codes70 70 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr70x3,y70g2]
  rfl
theorem V4.Data.y70g4 : inspectGroups codes70 70 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr70x4,y70g3]
  rfl
theorem V4.Data.y70g5 : inspectGroups codes70 70 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr70x5,y70g4]
  rfl
theorem V4.Data.y70g6 : inspectGroups codes70 70 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr70x6,y70g5]
  rfl
theorem V4.Data.y70g7 : inspectGroups codes70 70 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr70x7,y70g6]
  rfl
theorem V4.Data.y70g8 : inspectGroups codes70 70 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr70x8,y70g7]
  rfl
theorem V4.Data.y70g9 : inspectGroups codes70 70 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr70x9,y70g8]
  rfl

