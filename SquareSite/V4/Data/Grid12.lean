import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer8
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang12 "turn12" 10
#plan V4.Data.rt12 "tile12"
noncomputable def V4.Data.gp12 : Product := ⟨lay,nc8,8,7897,8⟩
#kernel_true V4.Data.covers12P : (full rt12 750907 1265264).ok
#kernel_true V4.Data.covers12C0 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 0 50
#kernel_true V4.Data.covers12C50 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 50 50
#kernel_true V4.Data.covers12C100 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 100 50
#kernel_true V4.Data.covers12C150 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 150 50
#kernel_true V4.Data.covers12C200 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 200 50
#kernel_true V4.Data.covers12C250 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 250 50
#kernel_true V4.Data.covers12C300 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 300 50
#kernel_true V4.Data.covers12C350 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 350 50
#kernel_true V4.Data.covers12C400 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 400 50
#kernel_true V4.Data.covers12C450 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 450 50
#kernel_true V4.Data.covers12C500 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 500 50
#kernel_true V4.Data.covers12C550 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 550 50
#kernel_true V4.Data.covers12C600 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 600 50
#kernel_true V4.Data.covers12C650 : batch (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 650 25
theorem V4.Data.covers12 : Checked (full rt12 750907 1265264) (V4.Net.atN wf) (gp12.efficient (V4.Net.atN ang12)) 675 := ⟨V4.Data.covers12P,(join (join (join (verified V4.Data.covers12C0) (join (verified V4.Data.covers12C50) (verified V4.Data.covers12C100))) (join (join (verified V4.Data.covers12C150) (verified V4.Data.covers12C200)) (join (verified V4.Data.covers12C250) (verified V4.Data.covers12C300)))) (join (join (verified V4.Data.covers12C350) (join (verified V4.Data.covers12C400) (verified V4.Data.covers12C450))) (join (join (verified V4.Data.covers12C500) (verified V4.Data.covers12C550)) (join (verified V4.Data.covers12C600) (verified V4.Data.covers12C650)))))⟩
