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
#table V4.Data.ang19 "turn19" 10
#plan V4.Data.rt19 "tile19"
noncomputable def V4.Data.gp19 : Product := ⟨lay,nc9,9,8363,6⟩
#kernel_true V4.Data.covers19P : (full rt19 750907 1241136).ok
#kernel_true V4.Data.covers19C0 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 0 50
#kernel_true V4.Data.covers19C50 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 50 50
#kernel_true V4.Data.covers19C100 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 100 50
#kernel_true V4.Data.covers19C150 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 150 50
#kernel_true V4.Data.covers19C200 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 200 50
#kernel_true V4.Data.covers19C250 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 250 50
#kernel_true V4.Data.covers19C300 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 300 50
#kernel_true V4.Data.covers19C350 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 350 50
#kernel_true V4.Data.covers19C400 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 400 50
#kernel_true V4.Data.covers19C450 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 450 50
#kernel_true V4.Data.covers19C500 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 500 50
#kernel_true V4.Data.covers19C550 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 550 50
#kernel_true V4.Data.covers19C600 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 600 50
#kernel_true V4.Data.covers19C650 : batch (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 650 25
theorem V4.Data.covers19 : Checked (full rt19 750907 1241136) (V4.Net.atN wf) (gp19.efficient (V4.Net.atN ang19)) 675 := ⟨V4.Data.covers19P,(join (join (join (verified V4.Data.covers19C0) (join (verified V4.Data.covers19C50) (verified V4.Data.covers19C100))) (join (join (verified V4.Data.covers19C150) (verified V4.Data.covers19C200)) (join (verified V4.Data.covers19C250) (verified V4.Data.covers19C300)))) (join (join (verified V4.Data.covers19C350) (join (verified V4.Data.covers19C400) (verified V4.Data.covers19C450))) (join (join (verified V4.Data.covers19C500) (verified V4.Data.covers19C550)) (join (verified V4.Data.covers19C600) (verified V4.Data.covers19C650)))))⟩
