import SquareSite.V4.Data.Extend10S0
import SquareSite.V4.Data.Extend10S1
import SquareSite.V4.Data.Extend10S2
import SquareSite.V4.Data.Extend10S3
import SquareSite.V4.Data.Extend10S4
import SquareSite.V4.Data.Extend10S5
import SquareSite.V4.Data.Extend10S6
import SquareSite.V4.Data.Extend10S7
import SquareSite.V4.Data.Extend10S8
import SquareSite.V4.Data.Extend10S9
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start10r0 : allOf total10 1 = true := by
  rw [allOf,plain10r0,allOf]
  rfl
theorem V4.Data.start10r1 : allOf total10 2 = true := by
  rw [allOf,plain10r1,start10r0]
  rfl
theorem V4.Data.start10r2 : allOf total10 3 = true := by
  rw [allOf,plain10r2,start10r1]
  rfl
theorem V4.Data.start10r3 : allOf total10 4 = true := by
  rw [allOf,plain10r3,start10r2]
  rfl
theorem V4.Data.start10r4 : allOf total10 5 = true := by
  rw [allOf,plain10r4,start10r3]
  rfl
theorem V4.Data.start10r5 : allOf total10 6 = true := by
  rw [allOf,plain10r5,start10r4]
  rfl
theorem V4.Data.start10r6 : allOf total10 7 = true := by
  rw [allOf,plain10r6,start10r5]
  rfl
theorem V4.Data.start10r7 : allOf total10 8 = true := by
  rw [allOf,plain10r7,start10r6]
  rfl
theorem V4.Data.start10r8 : allOf total10 9 = true := by
  rw [allOf,plain10r8,start10r7]
  rfl
theorem V4.Data.start10r9 : allOf total10 10 = true := by
  rw [allOf,plain10r9,start10r8]
  rfl
#kernel_true V4.Data.included10P : (routing total10 nc10 10 pick10).ok
#kernel_true V4.Data.included10C0 : batch (routing total10 nc10 10 pick10) (nc10.v) (total10.v) 0 84
#kernel_true V4.Data.included10C84 : batch (routing total10 nc10 10 pick10) (nc10.v) (total10.v) 84 84
theorem V4.Data.included10 : Checked (routing total10 nc10 10 pick10) (nc10.v) (total10.v) 168 := ⟨V4.Data.included10P,(join (verified V4.Data.included10C0) (verified V4.Data.included10C84))⟩
