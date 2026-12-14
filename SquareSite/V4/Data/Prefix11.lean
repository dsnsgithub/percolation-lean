import SquareSite.V4.Data.Extend11S0
import SquareSite.V4.Data.Extend11S1
import SquareSite.V4.Data.Extend11S2
import SquareSite.V4.Data.Extend11S3
import SquareSite.V4.Data.Extend11S4
import SquareSite.V4.Data.Extend11S5
import SquareSite.V4.Data.Extend11S6
import SquareSite.V4.Data.Extend11S7
import SquareSite.V4.Data.Extend11S8
import SquareSite.V4.Data.Extend11S9
import SquareSite.V4.Data.Extend11S10
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start11r0 : allOf total11 1 = true := by
  rw [allOf,plain11r0,allOf]
  rfl
theorem V4.Data.start11r1 : allOf total11 2 = true := by
  rw [allOf,plain11r1,start11r0]
  rfl
theorem V4.Data.start11r2 : allOf total11 3 = true := by
  rw [allOf,plain11r2,start11r1]
  rfl
theorem V4.Data.start11r3 : allOf total11 4 = true := by
  rw [allOf,plain11r3,start11r2]
  rfl
theorem V4.Data.start11r4 : allOf total11 5 = true := by
  rw [allOf,plain11r4,start11r3]
  rfl
theorem V4.Data.start11r5 : allOf total11 6 = true := by
  rw [allOf,plain11r5,start11r4]
  rfl
theorem V4.Data.start11r6 : allOf total11 7 = true := by
  rw [allOf,plain11r6,start11r5]
  rfl
theorem V4.Data.start11r7 : allOf total11 8 = true := by
  rw [allOf,plain11r7,start11r6]
  rfl
theorem V4.Data.start11r8 : allOf total11 9 = true := by
  rw [allOf,plain11r8,start11r7]
  rfl
theorem V4.Data.start11r9 : allOf total11 10 = true := by
  rw [allOf,plain11r9,start11r8]
  rfl
theorem V4.Data.start11r10 : allOf total11 11 = true := by
  rw [allOf,plain11r10,start11r9]
  rfl
#kernel_true V4.Data.included11P : (routing total11 nc11 11 pick11).ok
#kernel_true V4.Data.included11C0 : batch (routing total11 nc11 11 pick11) (nc11.v) (total11.v) 0 42
#kernel_true V4.Data.included11C42 : batch (routing total11 nc11 11 pick11) (nc11.v) (total11.v) 42 42
#kernel_true V4.Data.included11C84 : batch (routing total11 nc11 11 pick11) (nc11.v) (total11.v) 84 42
#kernel_true V4.Data.included11C126 : batch (routing total11 nc11 11 pick11) (nc11.v) (total11.v) 126 42
theorem V4.Data.included11 : Checked (routing total11 nc11 11 pick11) (nc11.v) (total11.v) 168 := ⟨V4.Data.included11P,(join (join (verified V4.Data.included11C0) (verified V4.Data.included11C42)) (join (verified V4.Data.included11C84) (verified V4.Data.included11C126)))⟩
