import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang1 "turn1" 10
#plan V4.Data.rt1 "tile1"
noncomputable def V4.Data.gp1 : Product := ⟨lay,nc3,3,55,9⟩
#kernel_true V4.Data.covers1P : (full rt1 750907 1566).ok
#kernel_true V4.Data.covers1C0 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 0 80
#kernel_true V4.Data.covers1C80 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 80 80
#kernel_true V4.Data.covers1C160 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 160 80
#kernel_true V4.Data.covers1C240 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 240 80
#kernel_true V4.Data.covers1C320 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 320 80
#kernel_true V4.Data.covers1C400 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 400 80
#kernel_true V4.Data.covers1C480 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 480 80
#kernel_true V4.Data.covers1C560 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 560 80
#kernel_true V4.Data.covers1C640 : batch (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 640 35
theorem V4.Data.covers1 : Checked (full rt1 750907 1566) (V4.Net.atN wf) (gp1.efficient (V4.Net.atN ang1)) 675 := ⟨V4.Data.covers1P,(join (join (join (verified V4.Data.covers1C0) (verified V4.Data.covers1C80)) (join (verified V4.Data.covers1C160) (verified V4.Data.covers1C240))) (join (join (verified V4.Data.covers1C320) (verified V4.Data.covers1C400)) (join (verified V4.Data.covers1C480) (join (verified V4.Data.covers1C560) (verified V4.Data.covers1C640)))))⟩
