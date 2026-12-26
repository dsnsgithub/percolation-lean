import SquareSite.V4.Data.Extend2S0
import SquareSite.V4.Data.Extend2S1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start2r0 : allOf total2 1 = true := by
  rw [allOf,plain2r0,allOf]
  rfl
theorem V4.Data.start2r1 : allOf total2 2 = true := by
  rw [allOf,plain2r1,start2r0]
  rfl
#kernel_true V4.Data.included2P : (routing total2 nc2 2 pick2).ok
#kernel_true V4.Data.included2C0 : batch (routing total2 nc2 2 pick2) (nc2.v) (total2.v) 0 168
theorem V4.Data.included2 : Checked (routing total2 nc2 2 pick2) (nc2.v) (total2.v) 168 := ⟨V4.Data.included2P,(verified V4.Data.included2C0)⟩
