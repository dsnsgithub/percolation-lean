import SquareSite.V4.Data.Layer9
import SquareSite.V4.Data.Layer10
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc9 "dc9" 11
#plan V4.Data.dr9_0 "dr9_0"
#table V4.Data.do9 "do9" 11
#plan V4.Data.dr9_1 "dr9_1"
#kernel_true V4.Data.ds9 : plusAll (atC dc9) (atC do9) dy9.counts 22 144
#kernel_true V4.Data.da9_0P : (full dr9_0 1342 2979).ok
#kernel_true V4.Data.da9_0C0 : batch (full dr9_0 1342 2979) (dy10.key) (linkKey dy9 473088 22 false (atC dc9)) 0 675
#kernel_true V4.Data.da9_0C675 : batch (full dr9_0 1342 2979) (dy10.key) (linkKey dy9 473088 22 false (atC dc9)) 675 1728
theorem V4.Data.da9_0 : Checked (full dr9_0 1342 2979) (dy10.key) (linkKey dy9 473088 22 false (atC dc9)) 2403 := ⟨V4.Data.da9_0P,(join (verified V4.Data.da9_0C0) (verified V4.Data.da9_0C675))⟩
#kernel_true V4.Data.da9_1P : (full dr9_1 1342 2979).ok
#kernel_true V4.Data.da9_1C0 : batch (full dr9_1 1342 2979) (dy10.key) (linkKey dy9 473088 22 true (atC do9)) 0 675
#kernel_true V4.Data.da9_1C675 : batch (full dr9_1 1342 2979) (dy10.key) (linkKey dy9 473088 22 true (atC do9)) 675 1728
theorem V4.Data.da9_1 : Checked (full dr9_1 1342 2979) (dy10.key) (linkKey dy9 473088 22 true (atC do9)) 2403 := ⟨V4.Data.da9_1P,(join (verified V4.Data.da9_1C0) (verified V4.Data.da9_1C675))⟩
theorem V4.Data.dok9 : StepOK dy9 dy10 473088 22 (atC dc9) (atC do9) dr9_0 dr9_1 := ⟨da9_0,da9_1,ds9⟩

