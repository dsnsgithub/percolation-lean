import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer9
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang20 "turn20" 10
#plan V4.Data.rt20 "tile20"
noncomputable def V4.Data.gp20 : Product := ⟨lay,nc9,9,8402,5⟩
#kernel_true V4.Data.covers20P : (full rt20 750907 859248).ok
#kernel_true V4.Data.covers20C0 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 0 50
#kernel_true V4.Data.covers20C50 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 50 50
#kernel_true V4.Data.covers20C100 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 100 50
#kernel_true V4.Data.covers20C150 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 150 50
#kernel_true V4.Data.covers20C200 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 200 50
#kernel_true V4.Data.covers20C250 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 250 50
#kernel_true V4.Data.covers20C300 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 300 50
#kernel_true V4.Data.covers20C350 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 350 50
#kernel_true V4.Data.covers20C400 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 400 50
#kernel_true V4.Data.covers20C450 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 450 50
#kernel_true V4.Data.covers20C500 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 500 50
#kernel_true V4.Data.covers20C550 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 550 50
#kernel_true V4.Data.covers20C600 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 600 50
#kernel_true V4.Data.covers20C650 : batch (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 650 25
theorem V4.Data.covers20 : Checked (full rt20 750907 859248) (V4.Net.atN wf) (gp20.efficient (V4.Net.atN ang20)) 675 := ⟨V4.Data.covers20P,(join (join (join (verified V4.Data.covers20C0) (join (verified V4.Data.covers20C50) (verified V4.Data.covers20C100))) (join (join (verified V4.Data.covers20C150) (verified V4.Data.covers20C200)) (join (verified V4.Data.covers20C250) (verified V4.Data.covers20C300)))) (join (join (verified V4.Data.covers20C350) (join (verified V4.Data.covers20C400) (verified V4.Data.covers20C450))) (join (join (verified V4.Data.covers20C500) (verified V4.Data.covers20C550)) (join (verified V4.Data.covers20C600) (verified V4.Data.covers20C650)))))⟩
