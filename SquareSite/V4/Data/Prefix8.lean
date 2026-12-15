import SquareSite.V4.Data.Extend8S0
import SquareSite.V4.Data.Extend8S1
import SquareSite.V4.Data.Extend8S2
import SquareSite.V4.Data.Extend8S3
import SquareSite.V4.Data.Extend8S4
import SquareSite.V4.Data.Extend8S5
import SquareSite.V4.Data.Extend8S6
import SquareSite.V4.Data.Extend8S7
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start8r0 : allOf total8 1 = true := by
  rw [allOf,plain8r0,allOf]
  rfl
theorem V4.Data.start8r1 : allOf total8 2 = true := by
  rw [allOf,plain8r1,start8r0]
  rfl
theorem V4.Data.start8r2 : allOf total8 3 = true := by
  rw [allOf,plain8r2,start8r1]
  rfl
theorem V4.Data.start8r3 : allOf total8 4 = true := by
  rw [allOf,plain8r3,start8r2]
  rfl
theorem V4.Data.start8r4 : allOf total8 5 = true := by
  rw [allOf,plain8r4,start8r3]
  rfl
theorem V4.Data.start8r5 : allOf total8 6 = true := by
  rw [allOf,plain8r5,start8r4]
  rfl
theorem V4.Data.start8r6 : allOf total8 7 = true := by
  rw [allOf,plain8r6,start8r5]
  rfl
theorem V4.Data.start8r7 : allOf total8 8 = true := by
  rw [allOf,plain8r7,start8r6]
  rfl
#kernel_true V4.Data.included8P : (routing total8 nc8 8 pick8).ok
#kernel_true V4.Data.included8C0 : batch (routing total8 nc8 8 pick8) (nc8.v) (total8.v) 0 168
theorem V4.Data.included8 : Checked (routing total8 nc8 8 pick8) (nc8.v) (total8.v) 168 := ⟨V4.Data.included8P,(verified V4.Data.included8C0)⟩
