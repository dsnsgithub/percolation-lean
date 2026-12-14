import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags58
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes58 (j : Nat) : Tags := [tag1856,tag1857,tag1858,tag1859,tag1860,tag1861,tag1862,tag1863,tag1864,tag1865,tag1866,tag1867,tag1868,tag1869,tag1870,tag1871,tag1872,tag1873,tag1874,tag1875,tag1876,tag1877,tag1878,tag1879,tag1880,tag1881,tag1882,tag1883,tag1884,tag1885,tag1886,tag1887].getD j zeroTags
#kernel_true V4.Data.yr58x0 : oneGroup codes58 58 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr58x1 : oneGroup codes58 58 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr58x2 : oneGroup codes58 58 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr58x3 : oneGroup codes58 58 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr58x4 : oneGroup codes58 58 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr58x5 : oneGroup codes58 58 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr58x6 : oneGroup codes58 58 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr58x7 : oneGroup codes58 58 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr58x8 : oneGroup codes58 58 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr58x9 : oneGroup codes58 58 5 addresses V4.Data.seq 9
theorem V4.Data.y58g0 : inspectGroups codes58 58 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr58x0,inspectGroups]
  rfl
theorem V4.Data.y58g1 : inspectGroups codes58 58 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr58x1,y58g0]
  rfl
theorem V4.Data.y58g2 : inspectGroups codes58 58 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr58x2,y58g1]
  rfl
theorem V4.Data.y58g3 : inspectGroups codes58 58 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr58x3,y58g2]
  rfl
theorem V4.Data.y58g4 : inspectGroups codes58 58 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr58x4,y58g3]
  rfl
theorem V4.Data.y58g5 : inspectGroups codes58 58 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr58x5,y58g4]
  rfl
theorem V4.Data.y58g6 : inspectGroups codes58 58 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr58x6,y58g5]
  rfl
theorem V4.Data.y58g7 : inspectGroups codes58 58 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr58x7,y58g6]
  rfl
theorem V4.Data.y58g8 : inspectGroups codes58 58 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr58x8,y58g7]
  rfl
theorem V4.Data.y58g9 : inspectGroups codes58 58 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr58x9,y58g8]
  rfl

