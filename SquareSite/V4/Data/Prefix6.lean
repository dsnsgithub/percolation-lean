import SquareSite.V4.Data.Extend6S0
import SquareSite.V4.Data.Extend6S1
import SquareSite.V4.Data.Extend6S2
import SquareSite.V4.Data.Extend6S3
import SquareSite.V4.Data.Extend6S4
import SquareSite.V4.Data.Extend6S5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start6r0 : allOf total6 1 = true := by
  rw [allOf,plain6r0,allOf]
  rfl
theorem V4.Data.start6r1 : allOf total6 2 = true := by
  rw [allOf,plain6r1,start6r0]
  rfl
theorem V4.Data.start6r2 : allOf total6 3 = true := by
  rw [allOf,plain6r2,start6r1]
  rfl
theorem V4.Data.start6r3 : allOf total6 4 = true := by
  rw [allOf,plain6r3,start6r2]
  rfl
theorem V4.Data.start6r4 : allOf total6 5 = true := by
  rw [allOf,plain6r4,start6r3]
  rfl
theorem V4.Data.start6r5 : allOf total6 6 = true := by
  rw [allOf,plain6r5,start6r4]
  rfl
#kernel_true V4.Data.included6P : (routing total6 nc6 6 pick6).ok
#kernel_true V4.Data.included6C0 : batch (routing total6 nc6 6 pick6) (nc6.v) (total6.v) 0 168
theorem V4.Data.included6 : Checked (routing total6 nc6 6 pick6) (nc6.v) (total6.v) 168 := ⟨V4.Data.included6P,(verified V4.Data.included6C0)⟩
