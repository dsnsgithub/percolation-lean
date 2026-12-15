import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer10
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang25 "turn25" 10
#plan V4.Data.rt25 "tile25"
noncomputable def V4.Data.gp25 : Product := ⟨lay,nc10,10,8469,4⟩
#kernel_true V4.Data.covers25P : (full rt25 750907 1133730).ok
#kernel_true V4.Data.covers25C0 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 0 50
#kernel_true V4.Data.covers25C50 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 50 50
#kernel_true V4.Data.covers25C100 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 100 50
#kernel_true V4.Data.covers25C150 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 150 50
#kernel_true V4.Data.covers25C200 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 200 50
#kernel_true V4.Data.covers25C250 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 250 50
#kernel_true V4.Data.covers25C300 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 300 50
#kernel_true V4.Data.covers25C350 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 350 50
#kernel_true V4.Data.covers25C400 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 400 50
#kernel_true V4.Data.covers25C450 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 450 50
#kernel_true V4.Data.covers25C500 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 500 50
#kernel_true V4.Data.covers25C550 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 550 50
#kernel_true V4.Data.covers25C600 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 600 50
#kernel_true V4.Data.covers25C650 : batch (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 650 25
theorem V4.Data.covers25 : Checked (full rt25 750907 1133730) (V4.Net.atN wf) (gp25.efficient (V4.Net.atN ang25)) 675 := ⟨V4.Data.covers25P,(join (join (join (verified V4.Data.covers25C0) (join (verified V4.Data.covers25C50) (verified V4.Data.covers25C100))) (join (join (verified V4.Data.covers25C150) (verified V4.Data.covers25C200)) (join (verified V4.Data.covers25C250) (verified V4.Data.covers25C300)))) (join (join (verified V4.Data.covers25C350) (join (verified V4.Data.covers25C400) (verified V4.Data.covers25C450))) (join (join (verified V4.Data.covers25C500) (verified V4.Data.covers25C550)) (join (verified V4.Data.covers25C600) (verified V4.Data.covers25C650)))))⟩
