import SquareSite.V4.Data.Layer10
import SquareSite.V4.Data.Layer11
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc10 "dc10" 11
#plan V4.Data.dr10_0 "dr10_0"
#table V4.Data.do10 "do10" 11
#plan V4.Data.dr10_1 "dr10_1"
#kernel_true V4.Data.ds10 : plusAll (atC dc10) (atC do10) dy10.counts 18 144
#kernel_true V4.Data.da10_0P : (full dr10_0 541 1342).ok
#kernel_true V4.Data.da10_0C0 : batch (full dr10_0 541 1342) (dy11.key) (linkKey dy10 210944 18 false (atC dc10)) 0 675
#kernel_true V4.Data.da10_0C675 : batch (full dr10_0 541 1342) (dy11.key) (linkKey dy10 210944 18 false (atC dc10)) 675 1728
theorem V4.Data.da10_0 : Checked (full dr10_0 541 1342) (dy11.key) (linkKey dy10 210944 18 false (atC dc10)) 2403 := ⟨V4.Data.da10_0P,(join (verified V4.Data.da10_0C0) (verified V4.Data.da10_0C675))⟩
#kernel_true V4.Data.da10_1P : (full dr10_1 541 1342).ok
#kernel_true V4.Data.da10_1C0 : batch (full dr10_1 541 1342) (dy11.key) (linkKey dy10 210944 18 true (atC do10)) 0 675
#kernel_true V4.Data.da10_1C675 : batch (full dr10_1 541 1342) (dy11.key) (linkKey dy10 210944 18 true (atC do10)) 675 1728
theorem V4.Data.da10_1 : Checked (full dr10_1 541 1342) (dy11.key) (linkKey dy10 210944 18 true (atC do10)) 2403 := ⟨V4.Data.da10_1P,(join (verified V4.Data.da10_1C0) (verified V4.Data.da10_1C675))⟩
theorem V4.Data.dok10 : StepOK dy10 dy11 210944 18 (atC dc10) (atC do10) dr10_0 dr10_1 := ⟨da10_0,da10_1,ds10⟩

