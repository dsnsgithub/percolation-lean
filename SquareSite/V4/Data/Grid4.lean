import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer6
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang4 "turn4" 10
#plan V4.Data.rt4 "tile4"
noncomputable def V4.Data.gp4 : Product := ⟨lay,nc6,6,3065,12⟩
#kernel_true V4.Data.covers4P : (full rt4 750907 1165230).ok
#kernel_true V4.Data.covers4C0 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 0 50
#kernel_true V4.Data.covers4C50 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 50 50
#kernel_true V4.Data.covers4C100 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 100 50
#kernel_true V4.Data.covers4C150 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 150 50
#kernel_true V4.Data.covers4C200 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 200 50
#kernel_true V4.Data.covers4C250 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 250 50
#kernel_true V4.Data.covers4C300 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 300 50
#kernel_true V4.Data.covers4C350 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 350 50
#kernel_true V4.Data.covers4C400 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 400 50
#kernel_true V4.Data.covers4C450 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 450 50
#kernel_true V4.Data.covers4C500 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 500 50
#kernel_true V4.Data.covers4C550 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 550 50
#kernel_true V4.Data.covers4C600 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 600 50
#kernel_true V4.Data.covers4C650 : batch (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 650 25
theorem V4.Data.covers4 : Checked (full rt4 750907 1165230) (V4.Net.atN wf) (gp4.efficient (V4.Net.atN ang4)) 675 := ⟨V4.Data.covers4P,(join (join (join (verified V4.Data.covers4C0) (join (verified V4.Data.covers4C50) (verified V4.Data.covers4C100))) (join (join (verified V4.Data.covers4C150) (verified V4.Data.covers4C200)) (join (verified V4.Data.covers4C250) (verified V4.Data.covers4C300)))) (join (join (verified V4.Data.covers4C350) (join (verified V4.Data.covers4C400) (verified V4.Data.covers4C450))) (join (join (verified V4.Data.covers4C500) (verified V4.Data.covers4C550)) (join (verified V4.Data.covers4C600) (verified V4.Data.covers4C650)))))⟩
