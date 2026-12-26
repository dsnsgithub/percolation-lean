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
#table V4.Data.ang9 "turn9" 10
#plan V4.Data.rt9 "tile9"
noncomputable def V4.Data.gp9 : Product := ⟨lay,nc8,8,7423,8⟩
#kernel_true V4.Data.covers9P : (full rt9 750907 1265264).ok
#kernel_true V4.Data.covers9C0 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 0 50
#kernel_true V4.Data.covers9C50 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 50 50
#kernel_true V4.Data.covers9C100 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 100 50
#kernel_true V4.Data.covers9C150 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 150 50
#kernel_true V4.Data.covers9C200 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 200 50
#kernel_true V4.Data.covers9C250 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 250 50
#kernel_true V4.Data.covers9C300 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 300 50
#kernel_true V4.Data.covers9C350 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 350 50
#kernel_true V4.Data.covers9C400 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 400 50
#kernel_true V4.Data.covers9C450 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 450 50
#kernel_true V4.Data.covers9C500 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 500 50
#kernel_true V4.Data.covers9C550 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 550 50
#kernel_true V4.Data.covers9C600 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 600 50
#kernel_true V4.Data.covers9C650 : batch (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 650 25
theorem V4.Data.covers9 : Checked (full rt9 750907 1265264) (V4.Net.atN wf) (gp9.efficient (V4.Net.atN ang9)) 675 := ⟨V4.Data.covers9P,(join (join (join (verified V4.Data.covers9C0) (join (verified V4.Data.covers9C50) (verified V4.Data.covers9C100))) (join (join (verified V4.Data.covers9C150) (verified V4.Data.covers9C200)) (join (verified V4.Data.covers9C250) (verified V4.Data.covers9C300)))) (join (join (verified V4.Data.covers9C350) (join (verified V4.Data.covers9C400) (verified V4.Data.covers9C450))) (join (join (verified V4.Data.covers9C500) (verified V4.Data.covers9C550)) (join (verified V4.Data.covers9C600) (verified V4.Data.covers9C650)))))⟩
