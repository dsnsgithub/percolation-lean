import SquareSite.V4.Data.Layer12
import SquareSite.V4.Data.Layer13
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc12 "dc12" 11
#plan V4.Data.dr12_0 "dr12_0"
#table V4.Data.do12 "do12" 11
#plan V4.Data.dr12_1 "dr12_1"
#kernel_true V4.Data.ds12 : plusAll (atC dc12) (atC do12) dy12.counts 11 144
#kernel_true V4.Data.da12_0P : (full dr12_0 37 135).ok
#kernel_true V4.Data.da12_0C0 : batch (full dr12_0 37 135) (dy13.key) (linkKey dy12 200704 11 false (atC dc12)) 0 675
#kernel_true V4.Data.da12_0C675 : batch (full dr12_0 37 135) (dy13.key) (linkKey dy12 200704 11 false (atC dc12)) 675 1728
theorem V4.Data.da12_0 : Checked (full dr12_0 37 135) (dy13.key) (linkKey dy12 200704 11 false (atC dc12)) 2403 := ⟨V4.Data.da12_0P,(join (verified V4.Data.da12_0C0) (verified V4.Data.da12_0C675))⟩
#kernel_true V4.Data.da12_1P : (full dr12_1 37 135).ok
#kernel_true V4.Data.da12_1C0 : batch (full dr12_1 37 135) (dy13.key) (linkKey dy12 200704 11 true (atC do12)) 0 675
#kernel_true V4.Data.da12_1C675 : batch (full dr12_1 37 135) (dy13.key) (linkKey dy12 200704 11 true (atC do12)) 675 1728
theorem V4.Data.da12_1 : Checked (full dr12_1 37 135) (dy13.key) (linkKey dy12 200704 11 true (atC do12)) 2403 := ⟨V4.Data.da12_1P,(join (verified V4.Data.da12_1C0) (verified V4.Data.da12_1C675))⟩
theorem V4.Data.dok12 : StepOK dy12 dy13 200704 11 (atC dc12) (atC do12) dr12_0 dr12_1 := ⟨da12_0,da12_1,ds12⟩

