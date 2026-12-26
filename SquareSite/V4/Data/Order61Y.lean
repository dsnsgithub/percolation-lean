import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags61
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes61 (j : Nat) : Tags := [tag1952,tag1953,tag1954,tag1955,tag1956,tag1957,tag1958,tag1959,tag1960,tag1961,tag1962,tag1963,tag1964,tag1965,tag1966,tag1967,tag1968,tag1969,tag1970,tag1971,tag1972,tag1973,tag1974,tag1975,tag1976,tag1977,tag1978,tag1979,tag1980,tag1981,tag1982,tag1983].getD j zeroTags
#kernel_true V4.Data.yr61x0 : oneGroup codes61 61 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr61x1 : oneGroup codes61 61 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr61x2 : oneGroup codes61 61 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr61x3 : oneGroup codes61 61 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr61x4 : oneGroup codes61 61 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr61x5 : oneGroup codes61 61 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr61x6 : oneGroup codes61 61 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr61x7 : oneGroup codes61 61 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr61x8 : oneGroup codes61 61 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr61x9 : oneGroup codes61 61 5 addresses V4.Data.seq 9
theorem V4.Data.y61g0 : inspectGroups codes61 61 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr61x0,inspectGroups]
  rfl
theorem V4.Data.y61g1 : inspectGroups codes61 61 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr61x1,y61g0]
  rfl
theorem V4.Data.y61g2 : inspectGroups codes61 61 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr61x2,y61g1]
  rfl
theorem V4.Data.y61g3 : inspectGroups codes61 61 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr61x3,y61g2]
  rfl
theorem V4.Data.y61g4 : inspectGroups codes61 61 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr61x4,y61g3]
  rfl
theorem V4.Data.y61g5 : inspectGroups codes61 61 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr61x5,y61g4]
  rfl
theorem V4.Data.y61g6 : inspectGroups codes61 61 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr61x6,y61g5]
  rfl
theorem V4.Data.y61g7 : inspectGroups codes61 61 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr61x7,y61g6]
  rfl
theorem V4.Data.y61g8 : inspectGroups codes61 61 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr61x8,y61g7]
  rfl
theorem V4.Data.y61g9 : inspectGroups codes61 61 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr61x9,y61g8]
  rfl

