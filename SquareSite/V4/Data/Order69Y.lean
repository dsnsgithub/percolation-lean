import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags69
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes69 (j : Nat) : Tags := [tag2208,tag2209,tag2210,tag2211,tag2212,tag2213,tag2214,tag2215,tag2216,tag2217,tag2218,tag2219,tag2220,tag2221,tag2222,tag2223,tag2224,tag2225,tag2226,tag2227,tag2228,tag2229,tag2230,tag2231,tag2232,tag2233,tag2234,tag2235,tag2236,tag2237,tag2238,tag2239].getD j zeroTags
#kernel_true V4.Data.yr69x0 : oneGroup codes69 69 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr69x1 : oneGroup codes69 69 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr69x2 : oneGroup codes69 69 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr69x3 : oneGroup codes69 69 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr69x4 : oneGroup codes69 69 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr69x5 : oneGroup codes69 69 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr69x6 : oneGroup codes69 69 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr69x7 : oneGroup codes69 69 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr69x8 : oneGroup codes69 69 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr69x9 : oneGroup codes69 69 5 addresses V4.Data.seq 9
theorem V4.Data.y69g0 : inspectGroups codes69 69 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr69x0,inspectGroups]
  rfl
theorem V4.Data.y69g1 : inspectGroups codes69 69 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr69x1,y69g0]
  rfl
theorem V4.Data.y69g2 : inspectGroups codes69 69 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr69x2,y69g1]
  rfl
theorem V4.Data.y69g3 : inspectGroups codes69 69 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr69x3,y69g2]
  rfl
theorem V4.Data.y69g4 : inspectGroups codes69 69 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr69x4,y69g3]
  rfl
theorem V4.Data.y69g5 : inspectGroups codes69 69 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr69x5,y69g4]
  rfl
theorem V4.Data.y69g6 : inspectGroups codes69 69 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr69x6,y69g5]
  rfl
theorem V4.Data.y69g7 : inspectGroups codes69 69 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr69x7,y69g6]
  rfl
theorem V4.Data.y69g8 : inspectGroups codes69 69 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr69x8,y69g7]
  rfl
theorem V4.Data.y69g9 : inspectGroups codes69 69 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr69x9,y69g8]
  rfl

