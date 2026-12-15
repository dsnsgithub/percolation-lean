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
#table V4.Data.ang11 "turn11" 10
#plan V4.Data.rt11 "tile11"
noncomputable def V4.Data.gp11 : Product := ⟨lay,nc8,8,7739,8⟩
#kernel_true V4.Data.covers11P : (full rt11 750907 1265264).ok
#kernel_true V4.Data.covers11C0 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 0 50
#kernel_true V4.Data.covers11C50 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 50 50
#kernel_true V4.Data.covers11C100 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 100 50
#kernel_true V4.Data.covers11C150 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 150 50
#kernel_true V4.Data.covers11C200 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 200 50
#kernel_true V4.Data.covers11C250 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 250 50
#kernel_true V4.Data.covers11C300 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 300 50
#kernel_true V4.Data.covers11C350 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 350 50
#kernel_true V4.Data.covers11C400 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 400 50
#kernel_true V4.Data.covers11C450 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 450 50
#kernel_true V4.Data.covers11C500 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 500 50
#kernel_true V4.Data.covers11C550 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 550 50
#kernel_true V4.Data.covers11C600 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 600 50
#kernel_true V4.Data.covers11C650 : batch (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 650 25
theorem V4.Data.covers11 : Checked (full rt11 750907 1265264) (V4.Net.atN wf) (gp11.efficient (V4.Net.atN ang11)) 675 := ⟨V4.Data.covers11P,(join (join (join (verified V4.Data.covers11C0) (join (verified V4.Data.covers11C50) (verified V4.Data.covers11C100))) (join (join (verified V4.Data.covers11C150) (verified V4.Data.covers11C200)) (join (verified V4.Data.covers11C250) (verified V4.Data.covers11C300)))) (join (join (verified V4.Data.covers11C350) (join (verified V4.Data.covers11C400) (verified V4.Data.covers11C450))) (join (join (verified V4.Data.covers11C500) (verified V4.Data.covers11C550)) (join (verified V4.Data.covers11C600) (verified V4.Data.covers11C650)))))⟩
