import SquareSite.V4.Data.Layer4
import SquareSite.V4.Data.Layer5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc4 "dc4" 11
#plan V4.Data.dr4_0 "dr4_0"
#table V4.Data.do4 "do4" 11
#plan V4.Data.dr4_1 "dr4_1"
#kernel_true V4.Data.ds4 : plusAll (atC dc4) (atC do4) dy4.counts 14 144
#kernel_true V4.Data.da4_0P : (full dr4_0 56844 84765).ok
#kernel_true V4.Data.da4_0C0 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 0 432
#kernel_true V4.Data.da4_0C432 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 432 243
#kernel_true V4.Data.da4_0C675 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 675 216
#kernel_true V4.Data.da4_0C891 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 891 216
#kernel_true V4.Data.da4_0C1107 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 1107 216
#kernel_true V4.Data.da4_0C1323 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 1323 216
#kernel_true V4.Data.da4_0C1539 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 1539 216
#kernel_true V4.Data.da4_0C1755 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 1755 216
#kernel_true V4.Data.da4_0C1971 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 1971 216
#kernel_true V4.Data.da4_0C2187 : batch (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 2187 216
theorem V4.Data.da4_0 : Checked (full dr4_0 56844 84765) (dy5.key) (linkKey dy4 13580672 14 false (atC dc4)) 2403 := ⟨V4.Data.da4_0P,(join (join (join (verified V4.Data.da4_0C0) (verified V4.Data.da4_0C432)) (join (verified V4.Data.da4_0C675) (join (verified V4.Data.da4_0C891) (verified V4.Data.da4_0C1107)))) (join (join (verified V4.Data.da4_0C1323) (verified V4.Data.da4_0C1539)) (join (verified V4.Data.da4_0C1755) (join (verified V4.Data.da4_0C1971) (verified V4.Data.da4_0C2187)))))⟩
#kernel_true V4.Data.da4_1P : (full dr4_1 56844 84765).ok
#kernel_true V4.Data.da4_1C0 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 0 432
#kernel_true V4.Data.da4_1C432 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 432 243
#kernel_true V4.Data.da4_1C675 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 675 216
#kernel_true V4.Data.da4_1C891 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 891 216
#kernel_true V4.Data.da4_1C1107 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 1107 216
#kernel_true V4.Data.da4_1C1323 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 1323 216
#kernel_true V4.Data.da4_1C1539 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 1539 216
#kernel_true V4.Data.da4_1C1755 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 1755 216
#kernel_true V4.Data.da4_1C1971 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 1971 216
#kernel_true V4.Data.da4_1C2187 : batch (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 2187 216
theorem V4.Data.da4_1 : Checked (full dr4_1 56844 84765) (dy5.key) (linkKey dy4 13580672 14 true (atC do4)) 2403 := ⟨V4.Data.da4_1P,(join (join (join (verified V4.Data.da4_1C0) (verified V4.Data.da4_1C432)) (join (verified V4.Data.da4_1C675) (join (verified V4.Data.da4_1C891) (verified V4.Data.da4_1C1107)))) (join (join (verified V4.Data.da4_1C1323) (verified V4.Data.da4_1C1539)) (join (verified V4.Data.da4_1C1755) (join (verified V4.Data.da4_1C1971) (verified V4.Data.da4_1C2187)))))⟩
theorem V4.Data.dok4 : StepOK dy4 dy5 13580672 14 (atC dc4) (atC do4) dr4_0 dr4_1 := ⟨da4_0,da4_1,ds4⟩

