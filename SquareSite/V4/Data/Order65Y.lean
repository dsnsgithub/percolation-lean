import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags65
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes65 (j : Nat) : Tags := [tag2080,tag2081,tag2082,tag2083,tag2084,tag2085,tag2086,tag2087,tag2088,tag2089,tag2090,tag2091,tag2092,tag2093,tag2094,tag2095,tag2096,tag2097,tag2098,tag2099,tag2100,tag2101,tag2102,tag2103,tag2104,tag2105,tag2106,tag2107,tag2108,tag2109,tag2110,tag2111].getD j zeroTags
#kernel_true V4.Data.yr65x0 : oneGroup codes65 65 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr65x1 : oneGroup codes65 65 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr65x2 : oneGroup codes65 65 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr65x3 : oneGroup codes65 65 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr65x4 : oneGroup codes65 65 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr65x5 : oneGroup codes65 65 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr65x6 : oneGroup codes65 65 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr65x7 : oneGroup codes65 65 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr65x8 : oneGroup codes65 65 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr65x9 : oneGroup codes65 65 5 addresses V4.Data.seq 9
theorem V4.Data.y65g0 : inspectGroups codes65 65 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr65x0,inspectGroups]
  rfl
theorem V4.Data.y65g1 : inspectGroups codes65 65 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr65x1,y65g0]
  rfl
theorem V4.Data.y65g2 : inspectGroups codes65 65 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr65x2,y65g1]
  rfl
theorem V4.Data.y65g3 : inspectGroups codes65 65 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr65x3,y65g2]
  rfl
theorem V4.Data.y65g4 : inspectGroups codes65 65 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr65x4,y65g3]
  rfl
theorem V4.Data.y65g5 : inspectGroups codes65 65 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr65x5,y65g4]
  rfl
theorem V4.Data.y65g6 : inspectGroups codes65 65 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr65x6,y65g5]
  rfl
theorem V4.Data.y65g7 : inspectGroups codes65 65 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr65x7,y65g6]
  rfl
theorem V4.Data.y65g8 : inspectGroups codes65 65 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr65x8,y65g7]
  rfl
theorem V4.Data.y65g9 : inspectGroups codes65 65 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr65x9,y65g8]
  rfl

