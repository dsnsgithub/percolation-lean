import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags60
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes60 (j : Nat) : Tags := [tag1920,tag1921,tag1922,tag1923,tag1924,tag1925,tag1926,tag1927,tag1928,tag1929,tag1930,tag1931,tag1932,tag1933,tag1934,tag1935,tag1936,tag1937,tag1938,tag1939,tag1940,tag1941,tag1942,tag1943,tag1944,tag1945,tag1946,tag1947,tag1948,tag1949,tag1950,tag1951].getD j zeroTags
#kernel_true V4.Data.yr60x0 : oneGroup codes60 60 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr60x1 : oneGroup codes60 60 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr60x2 : oneGroup codes60 60 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr60x3 : oneGroup codes60 60 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr60x4 : oneGroup codes60 60 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr60x5 : oneGroup codes60 60 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr60x6 : oneGroup codes60 60 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr60x7 : oneGroup codes60 60 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr60x8 : oneGroup codes60 60 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr60x9 : oneGroup codes60 60 5 addresses V4.Data.seq 9
theorem V4.Data.y60g0 : inspectGroups codes60 60 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr60x0,inspectGroups]
  rfl
theorem V4.Data.y60g1 : inspectGroups codes60 60 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr60x1,y60g0]
  rfl
theorem V4.Data.y60g2 : inspectGroups codes60 60 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr60x2,y60g1]
  rfl
theorem V4.Data.y60g3 : inspectGroups codes60 60 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr60x3,y60g2]
  rfl
theorem V4.Data.y60g4 : inspectGroups codes60 60 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr60x4,y60g3]
  rfl
theorem V4.Data.y60g5 : inspectGroups codes60 60 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr60x5,y60g4]
  rfl
theorem V4.Data.y60g6 : inspectGroups codes60 60 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr60x6,y60g5]
  rfl
theorem V4.Data.y60g7 : inspectGroups codes60 60 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr60x7,y60g6]
  rfl
theorem V4.Data.y60g8 : inspectGroups codes60 60 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr60x8,y60g7]
  rfl
theorem V4.Data.y60g9 : inspectGroups codes60 60 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr60x9,y60g8]
  rfl

