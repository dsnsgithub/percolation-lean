import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags67
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes67 (j : Nat) : Tags := [tag2144,tag2145,tag2146,tag2147,tag2148,tag2149,tag2150,tag2151,tag2152,tag2153,tag2154,tag2155,tag2156,tag2157,tag2158,tag2159,tag2160,tag2161,tag2162,tag2163,tag2164,tag2165,tag2166,tag2167,tag2168,tag2169,tag2170,tag2171,tag2172,tag2173,tag2174,tag2175].getD j zeroTags
#kernel_true V4.Data.yr67x0 : oneGroup codes67 67 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr67x1 : oneGroup codes67 67 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr67x2 : oneGroup codes67 67 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr67x3 : oneGroup codes67 67 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr67x4 : oneGroup codes67 67 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr67x5 : oneGroup codes67 67 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr67x6 : oneGroup codes67 67 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr67x7 : oneGroup codes67 67 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr67x8 : oneGroup codes67 67 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr67x9 : oneGroup codes67 67 5 addresses V4.Data.seq 9
theorem V4.Data.y67g0 : inspectGroups codes67 67 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr67x0,inspectGroups]
  rfl
theorem V4.Data.y67g1 : inspectGroups codes67 67 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr67x1,y67g0]
  rfl
theorem V4.Data.y67g2 : inspectGroups codes67 67 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr67x2,y67g1]
  rfl
theorem V4.Data.y67g3 : inspectGroups codes67 67 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr67x3,y67g2]
  rfl
theorem V4.Data.y67g4 : inspectGroups codes67 67 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr67x4,y67g3]
  rfl
theorem V4.Data.y67g5 : inspectGroups codes67 67 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr67x5,y67g4]
  rfl
theorem V4.Data.y67g6 : inspectGroups codes67 67 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr67x6,y67g5]
  rfl
theorem V4.Data.y67g7 : inspectGroups codes67 67 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr67x7,y67g6]
  rfl
theorem V4.Data.y67g8 : inspectGroups codes67 67 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr67x8,y67g7]
  rfl
theorem V4.Data.y67g9 : inspectGroups codes67 67 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr67x9,y67g8]
  rfl

