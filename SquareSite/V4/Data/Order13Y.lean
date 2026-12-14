import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags13
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes13 (j : Nat) : Tags := [tag416,tag417,tag418,tag419,tag420,tag421,tag422,tag423,tag424,tag425,tag426,tag427,tag428,tag429,tag430,tag431,tag432,tag433,tag434,tag435,tag436,tag437,tag438,tag439,tag440,tag441,tag442,tag443,tag444,tag445,tag446,tag447].getD j zeroTags
#kernel_true V4.Data.yr13x0 : oneGroup codes13 13 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr13x1 : oneGroup codes13 13 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr13x2 : oneGroup codes13 13 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr13x3 : oneGroup codes13 13 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr13x4 : oneGroup codes13 13 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr13x5 : oneGroup codes13 13 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr13x6 : oneGroup codes13 13 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr13x7 : oneGroup codes13 13 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr13x8 : oneGroup codes13 13 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr13x9 : oneGroup codes13 13 5 addresses V4.Data.seq 9
theorem V4.Data.y13g0 : inspectGroups codes13 13 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr13x0,inspectGroups]
  rfl
theorem V4.Data.y13g1 : inspectGroups codes13 13 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr13x1,y13g0]
  rfl
theorem V4.Data.y13g2 : inspectGroups codes13 13 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr13x2,y13g1]
  rfl
theorem V4.Data.y13g3 : inspectGroups codes13 13 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr13x3,y13g2]
  rfl
theorem V4.Data.y13g4 : inspectGroups codes13 13 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr13x4,y13g3]
  rfl
theorem V4.Data.y13g5 : inspectGroups codes13 13 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr13x5,y13g4]
  rfl
theorem V4.Data.y13g6 : inspectGroups codes13 13 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr13x6,y13g5]
  rfl
theorem V4.Data.y13g7 : inspectGroups codes13 13 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr13x7,y13g6]
  rfl
theorem V4.Data.y13g8 : inspectGroups codes13 13 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr13x8,y13g7]
  rfl
theorem V4.Data.y13g9 : inspectGroups codes13 13 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr13x9,y13g8]
  rfl

