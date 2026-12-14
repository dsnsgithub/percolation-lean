import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags16
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes16 (j : Nat) : Tags := [tag512,tag513,tag514,tag515,tag516,tag517,tag518,tag519,tag520,tag521,tag522,tag523,tag524,tag525,tag526,tag527,tag528,tag529,tag530,tag531,tag532,tag533,tag534,tag535,tag536,tag537,tag538,tag539,tag540,tag541,tag542,tag543].getD j zeroTags
#kernel_true V4.Data.yr16x0 : oneGroup codes16 16 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr16x1 : oneGroup codes16 16 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr16x2 : oneGroup codes16 16 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr16x3 : oneGroup codes16 16 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr16x4 : oneGroup codes16 16 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr16x5 : oneGroup codes16 16 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr16x6 : oneGroup codes16 16 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr16x7 : oneGroup codes16 16 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr16x8 : oneGroup codes16 16 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr16x9 : oneGroup codes16 16 5 addresses V4.Data.seq 9
theorem V4.Data.y16g0 : inspectGroups codes16 16 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr16x0,inspectGroups]
  rfl
theorem V4.Data.y16g1 : inspectGroups codes16 16 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr16x1,y16g0]
  rfl
theorem V4.Data.y16g2 : inspectGroups codes16 16 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr16x2,y16g1]
  rfl
theorem V4.Data.y16g3 : inspectGroups codes16 16 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr16x3,y16g2]
  rfl
theorem V4.Data.y16g4 : inspectGroups codes16 16 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr16x4,y16g3]
  rfl
theorem V4.Data.y16g5 : inspectGroups codes16 16 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr16x5,y16g4]
  rfl
theorem V4.Data.y16g6 : inspectGroups codes16 16 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr16x6,y16g5]
  rfl
theorem V4.Data.y16g7 : inspectGroups codes16 16 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr16x7,y16g6]
  rfl
theorem V4.Data.y16g8 : inspectGroups codes16 16 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr16x8,y16g7]
  rfl
theorem V4.Data.y16g9 : inspectGroups codes16 16 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr16x9,y16g8]
  rfl

