import SquareSite.V4.Data.Extend5S0
import SquareSite.V4.Data.Extend5S1
import SquareSite.V4.Data.Extend5S2
import SquareSite.V4.Data.Extend5S3
import SquareSite.V4.Data.Extend5S4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start5r0 : allOf total5 1 = true := by
  rw [allOf,plain5r0,allOf]
  rfl
theorem V4.Data.start5r1 : allOf total5 2 = true := by
  rw [allOf,plain5r1,start5r0]
  rfl
theorem V4.Data.start5r2 : allOf total5 3 = true := by
  rw [allOf,plain5r2,start5r1]
  rfl
theorem V4.Data.start5r3 : allOf total5 4 = true := by
  rw [allOf,plain5r3,start5r2]
  rfl
theorem V4.Data.start5r4 : allOf total5 5 = true := by
  rw [allOf,plain5r4,start5r3]
  rfl
#kernel_true V4.Data.included5P : (routing total5 nc5 5 pick5).ok
#kernel_true V4.Data.included5C0 : batch (routing total5 nc5 5 pick5) (nc5.v) (total5.v) 0 168
theorem V4.Data.included5 : Checked (routing total5 nc5 5 pick5) (nc5.v) (total5.v) 168 := ⟨V4.Data.included5P,(verified V4.Data.included5C0)⟩
