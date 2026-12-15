import SquareSite.V4.Data.Layer6
import SquareSite.V4.Data.Layer7
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc6 "dc6" 11
#plan V4.Data.dr6_0 "dr6_0"
#table V4.Data.do6 "do6" 11
#plan V4.Data.dr6_1 "dr6_1"
#kernel_true V4.Data.ds6 : plusAll (atC dc6) (atC do6) dy6.counts 8 144
#kernel_true V4.Data.da6_0P : (full dr6_0 13732 28661).ok
#kernel_true V4.Data.da6_0C0 : batch (full dr6_0 13732 28661) (dy7.key) (linkKey dy6 13056128 8 false (atC dc6)) 0 675
#kernel_true V4.Data.da6_0C675 : batch (full dr6_0 13732 28661) (dy7.key) (linkKey dy6 13056128 8 false (atC dc6)) 675 432
#kernel_true V4.Data.da6_0C1107 : batch (full dr6_0 13732 28661) (dy7.key) (linkKey dy6 13056128 8 false (atC dc6)) 1107 432
#kernel_true V4.Data.da6_0C1539 : batch (full dr6_0 13732 28661) (dy7.key) (linkKey dy6 13056128 8 false (atC dc6)) 1539 432
#kernel_true V4.Data.da6_0C1971 : batch (full dr6_0 13732 28661) (dy7.key) (linkKey dy6 13056128 8 false (atC dc6)) 1971 432
theorem V4.Data.da6_0 : Checked (full dr6_0 13732 28661) (dy7.key) (linkKey dy6 13056128 8 false (atC dc6)) 2403 := ⟨V4.Data.da6_0P,(join (join (verified V4.Data.da6_0C0) (verified V4.Data.da6_0C675)) (join (verified V4.Data.da6_0C1107) (join (verified V4.Data.da6_0C1539) (verified V4.Data.da6_0C1971))))⟩
#kernel_true V4.Data.da6_1P : (full dr6_1 13732 28661).ok
#kernel_true V4.Data.da6_1C0 : batch (full dr6_1 13732 28661) (dy7.key) (linkKey dy6 13056128 8 true (atC do6)) 0 675
#kernel_true V4.Data.da6_1C675 : batch (full dr6_1 13732 28661) (dy7.key) (linkKey dy6 13056128 8 true (atC do6)) 675 432
#kernel_true V4.Data.da6_1C1107 : batch (full dr6_1 13732 28661) (dy7.key) (linkKey dy6 13056128 8 true (atC do6)) 1107 432
#kernel_true V4.Data.da6_1C1539 : batch (full dr6_1 13732 28661) (dy7.key) (linkKey dy6 13056128 8 true (atC do6)) 1539 432
#kernel_true V4.Data.da6_1C1971 : batch (full dr6_1 13732 28661) (dy7.key) (linkKey dy6 13056128 8 true (atC do6)) 1971 432
theorem V4.Data.da6_1 : Checked (full dr6_1 13732 28661) (dy7.key) (linkKey dy6 13056128 8 true (atC do6)) 2403 := ⟨V4.Data.da6_1P,(join (join (verified V4.Data.da6_1C0) (verified V4.Data.da6_1C675)) (join (verified V4.Data.da6_1C1107) (join (verified V4.Data.da6_1C1539) (verified V4.Data.da6_1C1971))))⟩
theorem V4.Data.dok6 : StepOK dy6 dy7 13056128 8 (atC dc6) (atC do6) dr6_0 dr6_1 := ⟨da6_0,da6_1,ds6⟩

