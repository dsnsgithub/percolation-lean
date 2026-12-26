import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags68
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes68 (j : Nat) : Tags := [tag2176,tag2177,tag2178,tag2179,tag2180,tag2181,tag2182,tag2183,tag2184,tag2185,tag2186,tag2187,tag2188,tag2189,tag2190,tag2191,tag2192,tag2193,tag2194,tag2195,tag2196,tag2197,tag2198,tag2199,tag2200,tag2201,tag2202,tag2203,tag2204,tag2205,tag2206,tag2207].getD j zeroTags
#kernel_true V4.Data.yr68x0 : oneGroup codes68 68 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr68x1 : oneGroup codes68 68 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr68x2 : oneGroup codes68 68 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr68x3 : oneGroup codes68 68 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr68x4 : oneGroup codes68 68 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr68x5 : oneGroup codes68 68 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr68x6 : oneGroup codes68 68 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr68x7 : oneGroup codes68 68 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr68x8 : oneGroup codes68 68 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr68x9 : oneGroup codes68 68 5 addresses V4.Data.seq 9
theorem V4.Data.y68g0 : inspectGroups codes68 68 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr68x0,inspectGroups]
  rfl
theorem V4.Data.y68g1 : inspectGroups codes68 68 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr68x1,y68g0]
  rfl
theorem V4.Data.y68g2 : inspectGroups codes68 68 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr68x2,y68g1]
  rfl
theorem V4.Data.y68g3 : inspectGroups codes68 68 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr68x3,y68g2]
  rfl
theorem V4.Data.y68g4 : inspectGroups codes68 68 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr68x4,y68g3]
  rfl
theorem V4.Data.y68g5 : inspectGroups codes68 68 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr68x5,y68g4]
  rfl
theorem V4.Data.y68g6 : inspectGroups codes68 68 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr68x6,y68g5]
  rfl
theorem V4.Data.y68g7 : inspectGroups codes68 68 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr68x7,y68g6]
  rfl
theorem V4.Data.y68g8 : inspectGroups codes68 68 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr68x8,y68g7]
  rfl
theorem V4.Data.y68g9 : inspectGroups codes68 68 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr68x9,y68g8]
  rfl

