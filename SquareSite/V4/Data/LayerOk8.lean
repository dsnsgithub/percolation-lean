import SquareSite.V4.Data.Layer8
import SquareSite.V4.Data.Layer9
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc8 "dc8" 11
#plan V4.Data.dr8_0 "dr8_0"
#table V4.Data.do8 "do8" 11
#plan V4.Data.dr8_1 "dr8_1"
#kernel_true V4.Data.ds8 : plusAll (atC dc8) (atC do8) dy8.counts 23 144
#kernel_true V4.Data.da8_0P : (full dr8_0 2979 6262).ok
#kernel_true V4.Data.da8_0C0 : batch (full dr8_0 2979 6262) (dy9.key) (linkKey dy8 4667392 23 false (atC dc8)) 0 675
#kernel_true V4.Data.da8_0C675 : batch (full dr8_0 2979 6262) (dy9.key) (linkKey dy8 4667392 23 false (atC dc8)) 675 864
#kernel_true V4.Data.da8_0C1539 : batch (full dr8_0 2979 6262) (dy9.key) (linkKey dy8 4667392 23 false (atC dc8)) 1539 864
theorem V4.Data.da8_0 : Checked (full dr8_0 2979 6262) (dy9.key) (linkKey dy8 4667392 23 false (atC dc8)) 2403 := ⟨V4.Data.da8_0P,(join (verified V4.Data.da8_0C0) (join (verified V4.Data.da8_0C675) (verified V4.Data.da8_0C1539)))⟩
#kernel_true V4.Data.da8_1P : (full dr8_1 2979 6262).ok
#kernel_true V4.Data.da8_1C0 : batch (full dr8_1 2979 6262) (dy9.key) (linkKey dy8 4667392 23 true (atC do8)) 0 675
#kernel_true V4.Data.da8_1C675 : batch (full dr8_1 2979 6262) (dy9.key) (linkKey dy8 4667392 23 true (atC do8)) 675 864
#kernel_true V4.Data.da8_1C1539 : batch (full dr8_1 2979 6262) (dy9.key) (linkKey dy8 4667392 23 true (atC do8)) 1539 864
theorem V4.Data.da8_1 : Checked (full dr8_1 2979 6262) (dy9.key) (linkKey dy8 4667392 23 true (atC do8)) 2403 := ⟨V4.Data.da8_1P,(join (verified V4.Data.da8_1C0) (join (verified V4.Data.da8_1C675) (verified V4.Data.da8_1C1539)))⟩
theorem V4.Data.dok8 : StepOK dy8 dy9 4667392 23 (atC dc8) (atC do8) dr8_0 dr8_1 := ⟨da8_0,da8_1,ds8⟩

