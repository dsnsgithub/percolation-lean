import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer11
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang27 "turn27" 10
#plan V4.Data.rt27 "tile27"
noncomputable def V4.Data.gp27 : Product := ⟨lay,nc11,11,8480,1⟩
#kernel_true V4.Data.covers27P : (full rt27 750907 994840).ok
#kernel_true V4.Data.covers27C0 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 0 50
#kernel_true V4.Data.covers27C50 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 50 50
#kernel_true V4.Data.covers27C100 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 100 50
#kernel_true V4.Data.covers27C150 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 150 50
#kernel_true V4.Data.covers27C200 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 200 50
#kernel_true V4.Data.covers27C250 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 250 50
#kernel_true V4.Data.covers27C300 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 300 50
#kernel_true V4.Data.covers27C350 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 350 50
#kernel_true V4.Data.covers27C400 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 400 50
#kernel_true V4.Data.covers27C450 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 450 50
#kernel_true V4.Data.covers27C500 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 500 50
#kernel_true V4.Data.covers27C550 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 550 50
#kernel_true V4.Data.covers27C600 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 600 50
#kernel_true V4.Data.covers27C650 : batch (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 650 25
theorem V4.Data.covers27 : Checked (full rt27 750907 994840) (V4.Net.atN wf) (gp27.efficient (V4.Net.atN ang27)) 675 := ⟨V4.Data.covers27P,(join (join (join (verified V4.Data.covers27C0) (join (verified V4.Data.covers27C50) (verified V4.Data.covers27C100))) (join (join (verified V4.Data.covers27C150) (verified V4.Data.covers27C200)) (join (verified V4.Data.covers27C250) (verified V4.Data.covers27C300)))) (join (join (verified V4.Data.covers27C350) (join (verified V4.Data.covers27C400) (verified V4.Data.covers27C450))) (join (join (verified V4.Data.covers27C500) (verified V4.Data.covers27C550)) (join (verified V4.Data.covers27C600) (verified V4.Data.covers27C650)))))⟩
