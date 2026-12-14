import SquareSite.V4.Data.Layer11
import SquareSite.V4.Data.Layer12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc11 "dc11" 11
#plan V4.Data.dr11_0 "dr11_0"
#table V4.Data.do11 "do11" 11
#plan V4.Data.dr11_1 "dr11_1"
#kernel_true V4.Data.ds11 : plusAll (atC dc11) (atC do11) dy11.counts 13 144
#kernel_true V4.Data.da11_0P : (full dr11_0 135 541).ok
#kernel_true V4.Data.da11_0C0 : batch (full dr11_0 135 541) (dy12.key) (linkKey dy11 202752 13 false (atC dc11)) 0 675
#kernel_true V4.Data.da11_0C675 : batch (full dr11_0 135 541) (dy12.key) (linkKey dy11 202752 13 false (atC dc11)) 675 1728
theorem V4.Data.da11_0 : Checked (full dr11_0 135 541) (dy12.key) (linkKey dy11 202752 13 false (atC dc11)) 2403 := ⟨V4.Data.da11_0P,(join (verified V4.Data.da11_0C0) (verified V4.Data.da11_0C675))⟩
#kernel_true V4.Data.da11_1P : (full dr11_1 135 541).ok
#kernel_true V4.Data.da11_1C0 : batch (full dr11_1 135 541) (dy12.key) (linkKey dy11 202752 13 true (atC do11)) 0 675
#kernel_true V4.Data.da11_1C675 : batch (full dr11_1 135 541) (dy12.key) (linkKey dy11 202752 13 true (atC do11)) 675 1728
theorem V4.Data.da11_1 : Checked (full dr11_1 135 541) (dy12.key) (linkKey dy11 202752 13 true (atC do11)) 2403 := ⟨V4.Data.da11_1P,(join (verified V4.Data.da11_1C0) (verified V4.Data.da11_1C675))⟩
theorem V4.Data.dok11 : StepOK dy11 dy12 202752 13 (atC dc11) (atC do11) dr11_0 dr11_1 := ⟨da11_0,da11_1,ds11⟩

