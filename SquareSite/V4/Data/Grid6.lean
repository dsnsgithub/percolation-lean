import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer7
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang6 "turn6" 10
#plan V4.Data.rt6 "tile6"
noncomputable def V4.Data.gp6 : Product := ⟨lay,nc7,7,6053,10⟩
#kernel_true V4.Data.covers6P : (full rt6 750907 1269268).ok
#kernel_true V4.Data.covers6C0 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 0 50
#kernel_true V4.Data.covers6C50 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 50 50
#kernel_true V4.Data.covers6C100 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 100 50
#kernel_true V4.Data.covers6C150 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 150 50
#kernel_true V4.Data.covers6C200 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 200 50
#kernel_true V4.Data.covers6C250 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 250 50
#kernel_true V4.Data.covers6C300 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 300 50
#kernel_true V4.Data.covers6C350 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 350 50
#kernel_true V4.Data.covers6C400 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 400 50
#kernel_true V4.Data.covers6C450 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 450 50
#kernel_true V4.Data.covers6C500 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 500 50
#kernel_true V4.Data.covers6C550 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 550 50
#kernel_true V4.Data.covers6C600 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 600 50
#kernel_true V4.Data.covers6C650 : batch (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 650 25
theorem V4.Data.covers6 : Checked (full rt6 750907 1269268) (V4.Net.atN wf) (gp6.efficient (V4.Net.atN ang6)) 675 := ⟨V4.Data.covers6P,(join (join (join (verified V4.Data.covers6C0) (join (verified V4.Data.covers6C50) (verified V4.Data.covers6C100))) (join (join (verified V4.Data.covers6C150) (verified V4.Data.covers6C200)) (join (verified V4.Data.covers6C250) (verified V4.Data.covers6C300)))) (join (join (verified V4.Data.covers6C350) (join (verified V4.Data.covers6C400) (verified V4.Data.covers6C450))) (join (join (verified V4.Data.covers6C500) (verified V4.Data.covers6C550)) (join (verified V4.Data.covers6C600) (verified V4.Data.covers6C650)))))⟩
