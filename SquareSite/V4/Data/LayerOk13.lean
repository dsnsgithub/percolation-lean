import SquareSite.V4.Data.Layer13
import SquareSite.V4.Data.Layer14
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc13 "dc13" 11
#plan V4.Data.dr13_0 "dr13_0"
#table V4.Data.do13 "do13" 11
#plan V4.Data.dr13_1 "dr13_1"
#kernel_true V4.Data.ds13 : plusAll (atC dc13) (atC do13) dy13.counts 16 144
#kernel_true V4.Data.da13_0P : (full dr13_0 7 37).ok
#kernel_true V4.Data.da13_0C0 : batch (full dr13_0 7 37) (dy14.key) (linkKey dy13 135168 16 false (atC dc13)) 0 675
#kernel_true V4.Data.da13_0C675 : batch (full dr13_0 7 37) (dy14.key) (linkKey dy13 135168 16 false (atC dc13)) 675 1728
theorem V4.Data.da13_0 : Checked (full dr13_0 7 37) (dy14.key) (linkKey dy13 135168 16 false (atC dc13)) 2403 := ⟨V4.Data.da13_0P,(join (verified V4.Data.da13_0C0) (verified V4.Data.da13_0C675))⟩
#kernel_true V4.Data.da13_1P : (full dr13_1 7 37).ok
#kernel_true V4.Data.da13_1C0 : batch (full dr13_1 7 37) (dy14.key) (linkKey dy13 135168 16 true (atC do13)) 0 675
#kernel_true V4.Data.da13_1C675 : batch (full dr13_1 7 37) (dy14.key) (linkKey dy13 135168 16 true (atC do13)) 675 1728
theorem V4.Data.da13_1 : Checked (full dr13_1 7 37) (dy14.key) (linkKey dy13 135168 16 true (atC do13)) 2403 := ⟨V4.Data.da13_1P,(join (verified V4.Data.da13_1C0) (verified V4.Data.da13_1C675))⟩
theorem V4.Data.dok13 : StepOK dy13 dy14 135168 16 (atC dc13) (atC do13) dr13_0 dr13_1 := ⟨da13_0,da13_1,ds13⟩

