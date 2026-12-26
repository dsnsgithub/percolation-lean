import SquareSite.V4.Data.Extend4S0
import SquareSite.V4.Data.Extend4S1
import SquareSite.V4.Data.Extend4S2
import SquareSite.V4.Data.Extend4S3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start4r0 : allOf total4 1 = true := by
  rw [allOf,plain4r0,allOf]
  rfl
theorem V4.Data.start4r1 : allOf total4 2 = true := by
  rw [allOf,plain4r1,start4r0]
  rfl
theorem V4.Data.start4r2 : allOf total4 3 = true := by
  rw [allOf,plain4r2,start4r1]
  rfl
theorem V4.Data.start4r3 : allOf total4 4 = true := by
  rw [allOf,plain4r3,start4r2]
  rfl
#kernel_true V4.Data.included4P : (routing total4 nc4 4 pick4).ok
#kernel_true V4.Data.included4C0 : batch (routing total4 nc4 4 pick4) (nc4.v) (total4.v) 0 168
theorem V4.Data.included4 : Checked (routing total4 nc4 4 pick4) (nc4.v) (total4.v) 168 := ⟨V4.Data.included4P,(verified V4.Data.included4C0)⟩
