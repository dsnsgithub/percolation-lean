import SquareSite.V4.Data.Layer3
import SquareSite.V4.Data.Layer4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc3 "dc3" 11
#plan V4.Data.dr3_0 "dr3_0"
#table V4.Data.do3 "do3" 11
#plan V4.Data.dr3_1 "dr3_1"
#kernel_true V4.Data.ds3 : plusAll (atC dc3) (atC do3) dy3.counts 21 144
#kernel_true V4.Data.da3_0P : (full dr3_0 84765 148328).ok
#kernel_true V4.Data.da3_0C0 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 0 288
#kernel_true V4.Data.da3_0C288 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 288 288
#kernel_true V4.Data.da3_0C576 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 576 99
#kernel_true V4.Data.da3_0C675 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 675 144
#kernel_true V4.Data.da3_0C819 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 819 144
#kernel_true V4.Data.da3_0C963 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 963 144
#kernel_true V4.Data.da3_0C1107 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 1107 144
#kernel_true V4.Data.da3_0C1251 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 1251 144
#kernel_true V4.Data.da3_0C1395 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 1395 144
#kernel_true V4.Data.da3_0C1539 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 1539 144
#kernel_true V4.Data.da3_0C1683 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 1683 144
#kernel_true V4.Data.da3_0C1827 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 1827 144
#kernel_true V4.Data.da3_0C1971 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 1971 144
#kernel_true V4.Data.da3_0C2115 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 2115 144
#kernel_true V4.Data.da3_0C2259 : batch (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 2259 144
theorem V4.Data.da3_0 : Checked (full dr3_0 84765 148328) (dy4.key) (linkKey dy3 13597056 21 false (atC dc3)) 2403 := ⟨V4.Data.da3_0P,(join (join (join (verified V4.Data.da3_0C0) (join (verified V4.Data.da3_0C288) (verified V4.Data.da3_0C576))) (join (join (verified V4.Data.da3_0C675) (verified V4.Data.da3_0C819)) (join (verified V4.Data.da3_0C963) (verified V4.Data.da3_0C1107)))) (join (join (join (verified V4.Data.da3_0C1251) (verified V4.Data.da3_0C1395)) (join (verified V4.Data.da3_0C1539) (verified V4.Data.da3_0C1683))) (join (join (verified V4.Data.da3_0C1827) (verified V4.Data.da3_0C1971)) (join (verified V4.Data.da3_0C2115) (verified V4.Data.da3_0C2259)))))⟩
#kernel_true V4.Data.da3_1P : (full dr3_1 84765 148328).ok
#kernel_true V4.Data.da3_1C0 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 0 288
#kernel_true V4.Data.da3_1C288 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 288 288
#kernel_true V4.Data.da3_1C576 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 576 99
#kernel_true V4.Data.da3_1C675 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 675 144
#kernel_true V4.Data.da3_1C819 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 819 144
#kernel_true V4.Data.da3_1C963 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 963 144
#kernel_true V4.Data.da3_1C1107 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 1107 144
#kernel_true V4.Data.da3_1C1251 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 1251 144
#kernel_true V4.Data.da3_1C1395 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 1395 144
#kernel_true V4.Data.da3_1C1539 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 1539 144
#kernel_true V4.Data.da3_1C1683 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 1683 144
#kernel_true V4.Data.da3_1C1827 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 1827 144
#kernel_true V4.Data.da3_1C1971 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 1971 144
#kernel_true V4.Data.da3_1C2115 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 2115 144
#kernel_true V4.Data.da3_1C2259 : batch (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 2259 144
theorem V4.Data.da3_1 : Checked (full dr3_1 84765 148328) (dy4.key) (linkKey dy3 13597056 21 true (atC do3)) 2403 := ⟨V4.Data.da3_1P,(join (join (join (verified V4.Data.da3_1C0) (join (verified V4.Data.da3_1C288) (verified V4.Data.da3_1C576))) (join (join (verified V4.Data.da3_1C675) (verified V4.Data.da3_1C819)) (join (verified V4.Data.da3_1C963) (verified V4.Data.da3_1C1107)))) (join (join (join (verified V4.Data.da3_1C1251) (verified V4.Data.da3_1C1395)) (join (verified V4.Data.da3_1C1539) (verified V4.Data.da3_1C1683))) (join (join (verified V4.Data.da3_1C1827) (verified V4.Data.da3_1C1971)) (join (verified V4.Data.da3_1C2115) (verified V4.Data.da3_1C2259)))))⟩
theorem V4.Data.dok3 : StepOK dy3 dy4 13597056 21 (atC dc3) (atC do3) dr3_0 dr3_1 := ⟨da3_0,da3_1,ds3⟩

