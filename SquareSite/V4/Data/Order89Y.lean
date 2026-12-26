import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags89
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes89 (j : Nat) : Tags := [tag2848,tag2849,tag2850,tag2851,tag2852,tag2853,tag2854,tag2855,tag2856,tag2857,tag2858,tag2859,tag2860,tag2861,tag2862,tag2863,tag2864,tag2865,tag2866,tag2867,tag2868,tag2869,tag2870,tag2871,tag2872,tag2873,tag2874,tag2875,tag2876,tag2877,tag2878,tag2879].getD j zeroTags
#kernel_true V4.Data.yr89x0 : oneGroup codes89 89 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr89x1 : oneGroup codes89 89 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr89x2 : oneGroup codes89 89 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr89x3 : oneGroup codes89 89 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr89x4 : oneGroup codes89 89 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr89x5 : oneGroup codes89 89 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr89x6 : oneGroup codes89 89 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr89x7 : oneGroup codes89 89 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr89x8 : oneGroup codes89 89 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr89x9 : oneGroup codes89 89 5 addresses V4.Data.seq 9
theorem V4.Data.y89g0 : inspectGroups codes89 89 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr89x0,inspectGroups]
  rfl
theorem V4.Data.y89g1 : inspectGroups codes89 89 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr89x1,y89g0]
  rfl
theorem V4.Data.y89g2 : inspectGroups codes89 89 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr89x2,y89g1]
  rfl
theorem V4.Data.y89g3 : inspectGroups codes89 89 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr89x3,y89g2]
  rfl
theorem V4.Data.y89g4 : inspectGroups codes89 89 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr89x4,y89g3]
  rfl
theorem V4.Data.y89g5 : inspectGroups codes89 89 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr89x5,y89g4]
  rfl
theorem V4.Data.y89g6 : inspectGroups codes89 89 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr89x6,y89g5]
  rfl
theorem V4.Data.y89g7 : inspectGroups codes89 89 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr89x7,y89g6]
  rfl
theorem V4.Data.y89g8 : inspectGroups codes89 89 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr89x8,y89g7]
  rfl
theorem V4.Data.y89g9 : inspectGroups codes89 89 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr89x9,y89g8]
  rfl

