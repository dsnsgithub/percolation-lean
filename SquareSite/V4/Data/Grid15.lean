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
#table V4.Data.ang15 "turn15" 10
#plan V4.Data.rt15 "tile15"
noncomputable def V4.Data.gp15 : Product := ⟨lay,nc9,9,8207,6⟩
#kernel_true V4.Data.covers15P : (full rt15 750907 1241136).ok
#kernel_true V4.Data.covers15C0 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 0 50
#kernel_true V4.Data.covers15C50 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 50 50
#kernel_true V4.Data.covers15C100 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 100 50
#kernel_true V4.Data.covers15C150 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 150 50
#kernel_true V4.Data.covers15C200 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 200 50
#kernel_true V4.Data.covers15C250 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 250 50
#kernel_true V4.Data.covers15C300 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 300 50
#kernel_true V4.Data.covers15C350 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 350 50
#kernel_true V4.Data.covers15C400 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 400 50
#kernel_true V4.Data.covers15C450 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 450 50
#kernel_true V4.Data.covers15C500 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 500 50
#kernel_true V4.Data.covers15C550 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 550 50
#kernel_true V4.Data.covers15C600 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 600 50
#kernel_true V4.Data.covers15C650 : batch (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 650 25
theorem V4.Data.covers15 : Checked (full rt15 750907 1241136) (V4.Net.atN wf) (gp15.efficient (V4.Net.atN ang15)) 675 := ⟨V4.Data.covers15P,(join (join (join (verified V4.Data.covers15C0) (join (verified V4.Data.covers15C50) (verified V4.Data.covers15C100))) (join (join (verified V4.Data.covers15C150) (verified V4.Data.covers15C200)) (join (verified V4.Data.covers15C250) (verified V4.Data.covers15C300)))) (join (join (verified V4.Data.covers15C350) (join (verified V4.Data.covers15C400) (verified V4.Data.covers15C450))) (join (join (verified V4.Data.covers15C500) (verified V4.Data.covers15C550)) (join (verified V4.Data.covers15C600) (verified V4.Data.covers15C650)))))⟩
