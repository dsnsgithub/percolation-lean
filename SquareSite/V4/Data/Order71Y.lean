import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags71
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes71 (j : Nat) : Tags := [tag2272,tag2273,tag2274,tag2275,tag2276,tag2277,tag2278,tag2279,tag2280,tag2281,tag2282,tag2283,tag2284,tag2285,tag2286,tag2287,tag2288,tag2289,tag2290,tag2291,tag2292,tag2293,tag2294,tag2295,tag2296,tag2297,tag2298,tag2299,tag2300,tag2301,tag2302,tag2303].getD j zeroTags
#kernel_true V4.Data.yr71x0 : oneGroup codes71 71 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr71x1 : oneGroup codes71 71 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr71x2 : oneGroup codes71 71 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr71x3 : oneGroup codes71 71 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr71x4 : oneGroup codes71 71 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr71x5 : oneGroup codes71 71 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr71x6 : oneGroup codes71 71 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr71x7 : oneGroup codes71 71 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr71x8 : oneGroup codes71 71 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr71x9 : oneGroup codes71 71 5 addresses V4.Data.seq 9
theorem V4.Data.y71g0 : inspectGroups codes71 71 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr71x0,inspectGroups]
  rfl
theorem V4.Data.y71g1 : inspectGroups codes71 71 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr71x1,y71g0]
  rfl
theorem V4.Data.y71g2 : inspectGroups codes71 71 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr71x2,y71g1]
  rfl
theorem V4.Data.y71g3 : inspectGroups codes71 71 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr71x3,y71g2]
  rfl
theorem V4.Data.y71g4 : inspectGroups codes71 71 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr71x4,y71g3]
  rfl
theorem V4.Data.y71g5 : inspectGroups codes71 71 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr71x5,y71g4]
  rfl
theorem V4.Data.y71g6 : inspectGroups codes71 71 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr71x6,y71g5]
  rfl
theorem V4.Data.y71g7 : inspectGroups codes71 71 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr71x7,y71g6]
  rfl
theorem V4.Data.y71g8 : inspectGroups codes71 71 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr71x8,y71g7]
  rfl
theorem V4.Data.y71g9 : inspectGroups codes71 71 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr71x9,y71g8]
  rfl

