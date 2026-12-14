import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags63
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes63 (j : Nat) : Tags := [tag2016,tag2017,tag2018,tag2019,tag2020,tag2021,tag2022,tag2023,tag2024,tag2025,tag2026,tag2027,tag2028,tag2029,tag2030,tag2031,tag2032,tag2033,tag2034,tag2035,tag2036,tag2037,tag2038,tag2039,tag2040,tag2041,tag2042,tag2043,tag2044,tag2045,tag2046,tag2047].getD j zeroTags
#kernel_true V4.Data.yr63x0 : oneGroup codes63 63 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr63x1 : oneGroup codes63 63 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr63x2 : oneGroup codes63 63 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr63x3 : oneGroup codes63 63 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr63x4 : oneGroup codes63 63 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr63x5 : oneGroup codes63 63 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr63x6 : oneGroup codes63 63 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr63x7 : oneGroup codes63 63 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr63x8 : oneGroup codes63 63 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr63x9 : oneGroup codes63 63 5 addresses V4.Data.seq 9
theorem V4.Data.y63g0 : inspectGroups codes63 63 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr63x0,inspectGroups]
  rfl
theorem V4.Data.y63g1 : inspectGroups codes63 63 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr63x1,y63g0]
  rfl
theorem V4.Data.y63g2 : inspectGroups codes63 63 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr63x2,y63g1]
  rfl
theorem V4.Data.y63g3 : inspectGroups codes63 63 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr63x3,y63g2]
  rfl
theorem V4.Data.y63g4 : inspectGroups codes63 63 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr63x4,y63g3]
  rfl
theorem V4.Data.y63g5 : inspectGroups codes63 63 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr63x5,y63g4]
  rfl
theorem V4.Data.y63g6 : inspectGroups codes63 63 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr63x6,y63g5]
  rfl
theorem V4.Data.y63g7 : inspectGroups codes63 63 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr63x7,y63g6]
  rfl
theorem V4.Data.y63g8 : inspectGroups codes63 63 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr63x8,y63g7]
  rfl
theorem V4.Data.y63g9 : inspectGroups codes63 63 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr63x9,y63g8]
  rfl

