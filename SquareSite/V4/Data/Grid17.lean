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
#table V4.Data.ang17 "turn17" 10
#plan V4.Data.rt17 "tile17"
noncomputable def V4.Data.gp17 : Product := ⟨lay,nc9,9,8285,6⟩
#kernel_true V4.Data.covers17P : (full rt17 750907 1241136).ok
#kernel_true V4.Data.covers17C0 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 0 50
#kernel_true V4.Data.covers17C50 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 50 50
#kernel_true V4.Data.covers17C100 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 100 50
#kernel_true V4.Data.covers17C150 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 150 50
#kernel_true V4.Data.covers17C200 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 200 50
#kernel_true V4.Data.covers17C250 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 250 50
#kernel_true V4.Data.covers17C300 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 300 50
#kernel_true V4.Data.covers17C350 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 350 50
#kernel_true V4.Data.covers17C400 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 400 50
#kernel_true V4.Data.covers17C450 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 450 50
#kernel_true V4.Data.covers17C500 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 500 50
#kernel_true V4.Data.covers17C550 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 550 50
#kernel_true V4.Data.covers17C600 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 600 50
#kernel_true V4.Data.covers17C650 : batch (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 650 25
theorem V4.Data.covers17 : Checked (full rt17 750907 1241136) (V4.Net.atN wf) (gp17.efficient (V4.Net.atN ang17)) 675 := ⟨V4.Data.covers17P,(join (join (join (verified V4.Data.covers17C0) (join (verified V4.Data.covers17C50) (verified V4.Data.covers17C100))) (join (join (verified V4.Data.covers17C150) (verified V4.Data.covers17C200)) (join (verified V4.Data.covers17C250) (verified V4.Data.covers17C300)))) (join (join (verified V4.Data.covers17C350) (join (verified V4.Data.covers17C400) (verified V4.Data.covers17C450))) (join (join (verified V4.Data.covers17C500) (verified V4.Data.covers17C550)) (join (verified V4.Data.covers17C600) (verified V4.Data.covers17C650)))))⟩
