import SquareSite.V4.Data.Extend3S0
import SquareSite.V4.Data.Extend3S1
import SquareSite.V4.Data.Extend3S2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start3r0 : allOf total3 1 = true := by
  rw [allOf,plain3r0,allOf]
  rfl
theorem V4.Data.start3r1 : allOf total3 2 = true := by
  rw [allOf,plain3r1,start3r0]
  rfl
theorem V4.Data.start3r2 : allOf total3 3 = true := by
  rw [allOf,plain3r2,start3r1]
  rfl
#kernel_true V4.Data.included3P : (routing total3 nc3 3 pick3).ok
#kernel_true V4.Data.included3C0 : batch (routing total3 nc3 3 pick3) (nc3.v) (total3.v) 0 168
theorem V4.Data.included3 : Checked (routing total3 nc3 3 pick3) (nc3.v) (total3.v) 168 := ⟨V4.Data.included3P,(verified V4.Data.included3C0)⟩
