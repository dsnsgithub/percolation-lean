import SquareSite.V4.Data.Extend7S0
import SquareSite.V4.Data.Extend7S1
import SquareSite.V4.Data.Extend7S2
import SquareSite.V4.Data.Extend7S3
import SquareSite.V4.Data.Extend7S4
import SquareSite.V4.Data.Extend7S5
import SquareSite.V4.Data.Extend7S6
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start7r0 : allOf total7 1 = true := by
  rw [allOf,plain7r0,allOf]
  rfl
theorem V4.Data.start7r1 : allOf total7 2 = true := by
  rw [allOf,plain7r1,start7r0]
  rfl
theorem V4.Data.start7r2 : allOf total7 3 = true := by
  rw [allOf,plain7r2,start7r1]
  rfl
theorem V4.Data.start7r3 : allOf total7 4 = true := by
  rw [allOf,plain7r3,start7r2]
  rfl
theorem V4.Data.start7r4 : allOf total7 5 = true := by
  rw [allOf,plain7r4,start7r3]
  rfl
theorem V4.Data.start7r5 : allOf total7 6 = true := by
  rw [allOf,plain7r5,start7r4]
  rfl
theorem V4.Data.start7r6 : allOf total7 7 = true := by
  rw [allOf,plain7r6,start7r5]
  rfl
#kernel_true V4.Data.included7P : (routing total7 nc7 7 pick7).ok
#kernel_true V4.Data.included7C0 : batch (routing total7 nc7 7 pick7) (nc7.v) (total7.v) 0 168
theorem V4.Data.included7 : Checked (routing total7 nc7 7 pick7) (nc7.v) (total7.v) 168 := ⟨V4.Data.included7P,(verified V4.Data.included7C0)⟩
