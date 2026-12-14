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
#table V4.Data.ang10 "turn10" 10
#plan V4.Data.rt10 "tile10"
noncomputable def V4.Data.gp10 : Product := ⟨lay,nc8,8,7581,8⟩
#kernel_true V4.Data.covers10P : (full rt10 750907 1265264).ok
#kernel_true V4.Data.covers10C0 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 0 50
#kernel_true V4.Data.covers10C50 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 50 50
#kernel_true V4.Data.covers10C100 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 100 50
#kernel_true V4.Data.covers10C150 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 150 50
#kernel_true V4.Data.covers10C200 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 200 50
#kernel_true V4.Data.covers10C250 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 250 50
#kernel_true V4.Data.covers10C300 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 300 50
#kernel_true V4.Data.covers10C350 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 350 50
#kernel_true V4.Data.covers10C400 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 400 50
#kernel_true V4.Data.covers10C450 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 450 50
#kernel_true V4.Data.covers10C500 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 500 50
#kernel_true V4.Data.covers10C550 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 550 50
#kernel_true V4.Data.covers10C600 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 600 50
#kernel_true V4.Data.covers10C650 : batch (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 650 25
theorem V4.Data.covers10 : Checked (full rt10 750907 1265264) (V4.Net.atN wf) (gp10.efficient (V4.Net.atN ang10)) 675 := ⟨V4.Data.covers10P,(join (join (join (verified V4.Data.covers10C0) (join (verified V4.Data.covers10C50) (verified V4.Data.covers10C100))) (join (join (verified V4.Data.covers10C150) (verified V4.Data.covers10C200)) (join (verified V4.Data.covers10C250) (verified V4.Data.covers10C300)))) (join (join (verified V4.Data.covers10C350) (join (verified V4.Data.covers10C400) (verified V4.Data.covers10C450))) (join (join (verified V4.Data.covers10C500) (verified V4.Data.covers10C550)) (join (verified V4.Data.covers10C600) (verified V4.Data.covers10C650)))))⟩
