import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags72
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes72 (j : Nat) : Tags := [tag2304,tag2305,tag2306,tag2307,tag2308,tag2309,tag2310,tag2311,tag2312,tag2313,tag2314,tag2315,tag2316,tag2317,tag2318,tag2319,tag2320,tag2321,tag2322,tag2323,tag2324,tag2325,tag2326,tag2327,tag2328,tag2329,tag2330,tag2331,tag2332,tag2333,tag2334,tag2335].getD j zeroTags
#kernel_true V4.Data.yr72x0 : oneGroup codes72 72 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr72x1 : oneGroup codes72 72 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr72x2 : oneGroup codes72 72 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr72x3 : oneGroup codes72 72 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr72x4 : oneGroup codes72 72 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr72x5 : oneGroup codes72 72 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr72x6 : oneGroup codes72 72 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr72x7 : oneGroup codes72 72 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr72x8 : oneGroup codes72 72 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr72x9 : oneGroup codes72 72 5 addresses V4.Data.seq 9
theorem V4.Data.y72g0 : inspectGroups codes72 72 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr72x0,inspectGroups]
  rfl
theorem V4.Data.y72g1 : inspectGroups codes72 72 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr72x1,y72g0]
  rfl
theorem V4.Data.y72g2 : inspectGroups codes72 72 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr72x2,y72g1]
  rfl
theorem V4.Data.y72g3 : inspectGroups codes72 72 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr72x3,y72g2]
  rfl
theorem V4.Data.y72g4 : inspectGroups codes72 72 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr72x4,y72g3]
  rfl
theorem V4.Data.y72g5 : inspectGroups codes72 72 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr72x5,y72g4]
  rfl
theorem V4.Data.y72g6 : inspectGroups codes72 72 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr72x6,y72g5]
  rfl
theorem V4.Data.y72g7 : inspectGroups codes72 72 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr72x7,y72g6]
  rfl
theorem V4.Data.y72g8 : inspectGroups codes72 72 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr72x8,y72g7]
  rfl
theorem V4.Data.y72g9 : inspectGroups codes72 72 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr72x9,y72g8]
  rfl

