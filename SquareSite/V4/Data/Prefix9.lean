import SquareSite.V4.Data.Extend9S0
import SquareSite.V4.Data.Extend9S1
import SquareSite.V4.Data.Extend9S2
import SquareSite.V4.Data.Extend9S3
import SquareSite.V4.Data.Extend9S4
import SquareSite.V4.Data.Extend9S5
import SquareSite.V4.Data.Extend9S6
import SquareSite.V4.Data.Extend9S7
import SquareSite.V4.Data.Extend9S8
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start9r0 : allOf total9 1 = true := by
  rw [allOf,plain9r0,allOf]
  rfl
theorem V4.Data.start9r1 : allOf total9 2 = true := by
  rw [allOf,plain9r1,start9r0]
  rfl
theorem V4.Data.start9r2 : allOf total9 3 = true := by
  rw [allOf,plain9r2,start9r1]
  rfl
theorem V4.Data.start9r3 : allOf total9 4 = true := by
  rw [allOf,plain9r3,start9r2]
  rfl
theorem V4.Data.start9r4 : allOf total9 5 = true := by
  rw [allOf,plain9r4,start9r3]
  rfl
theorem V4.Data.start9r5 : allOf total9 6 = true := by
  rw [allOf,plain9r5,start9r4]
  rfl
theorem V4.Data.start9r6 : allOf total9 7 = true := by
  rw [allOf,plain9r6,start9r5]
  rfl
theorem V4.Data.start9r7 : allOf total9 8 = true := by
  rw [allOf,plain9r7,start9r6]
  rfl
theorem V4.Data.start9r8 : allOf total9 9 = true := by
  rw [allOf,plain9r8,start9r7]
  rfl
#kernel_true V4.Data.included9P : (routing total9 nc9 9 pick9).ok
#kernel_true V4.Data.included9C0 : batch (routing total9 nc9 9 pick9) (nc9.v) (total9.v) 0 168
theorem V4.Data.included9 : Checked (routing total9 nc9 9 pick9) (nc9.v) (total9.v) 168 := ⟨V4.Data.included9P,(verified V4.Data.included9C0)⟩
