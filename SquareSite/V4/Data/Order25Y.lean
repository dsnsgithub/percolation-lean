import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags25
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes25 (j : Nat) : Tags := [tag800,tag801,tag802,tag803,tag804,tag805,tag806,tag807,tag808,tag809,tag810,tag811,tag812,tag813,tag814,tag815,tag816,tag817,tag818,tag819,tag820,tag821,tag822,tag823,tag824,tag825,tag826,tag827,tag828,tag829,tag830,tag831].getD j zeroTags
#kernel_true V4.Data.yr25x0 : oneGroup codes25 25 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr25x1 : oneGroup codes25 25 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr25x2 : oneGroup codes25 25 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr25x3 : oneGroup codes25 25 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr25x4 : oneGroup codes25 25 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr25x5 : oneGroup codes25 25 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr25x6 : oneGroup codes25 25 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr25x7 : oneGroup codes25 25 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr25x8 : oneGroup codes25 25 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr25x9 : oneGroup codes25 25 5 addresses V4.Data.seq 9
theorem V4.Data.y25g0 : inspectGroups codes25 25 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr25x0,inspectGroups]
  rfl
theorem V4.Data.y25g1 : inspectGroups codes25 25 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr25x1,y25g0]
  rfl
theorem V4.Data.y25g2 : inspectGroups codes25 25 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr25x2,y25g1]
  rfl
theorem V4.Data.y25g3 : inspectGroups codes25 25 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr25x3,y25g2]
  rfl
theorem V4.Data.y25g4 : inspectGroups codes25 25 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr25x4,y25g3]
  rfl
theorem V4.Data.y25g5 : inspectGroups codes25 25 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr25x5,y25g4]
  rfl
theorem V4.Data.y25g6 : inspectGroups codes25 25 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr25x6,y25g5]
  rfl
theorem V4.Data.y25g7 : inspectGroups codes25 25 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr25x7,y25g6]
  rfl
theorem V4.Data.y25g8 : inspectGroups codes25 25 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr25x8,y25g7]
  rfl
theorem V4.Data.y25g9 : inspectGroups codes25 25 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr25x9,y25g8]
  rfl

