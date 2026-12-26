import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang0 "turn0" 10
#plan V4.Data.rt0 "tile0"
noncomputable def V4.Data.gp0 : Product := ⟨lay,nc2,2,6,6⟩
#kernel_true V4.Data.covers0P : (full rt0 750907 49).ok
#kernel_true V4.Data.covers0C0 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 0 80
#kernel_true V4.Data.covers0C80 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 80 80
#kernel_true V4.Data.covers0C160 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 160 80
#kernel_true V4.Data.covers0C240 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 240 80
#kernel_true V4.Data.covers0C320 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 320 80
#kernel_true V4.Data.covers0C400 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 400 80
#kernel_true V4.Data.covers0C480 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 480 80
#kernel_true V4.Data.covers0C560 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 560 80
#kernel_true V4.Data.covers0C640 : batch (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 640 35
theorem V4.Data.covers0 : Checked (full rt0 750907 49) (V4.Net.atN wf) (gp0.efficient (V4.Net.atN ang0)) 675 := ⟨V4.Data.covers0P,(join (join (join (verified V4.Data.covers0C0) (verified V4.Data.covers0C80)) (join (verified V4.Data.covers0C160) (verified V4.Data.covers0C240))) (join (join (verified V4.Data.covers0C320) (verified V4.Data.covers0C400)) (join (verified V4.Data.covers0C480) (join (verified V4.Data.covers0C560) (verified V4.Data.covers0C640)))))⟩
