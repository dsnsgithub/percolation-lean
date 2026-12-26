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
#table V4.Data.ang8 "turn8" 10
#plan V4.Data.rt8 "tile8"
noncomputable def V4.Data.gp8 : Product := ⟨lay,nc8,8,7265,8⟩
#kernel_true V4.Data.covers8P : (full rt8 750907 1265264).ok
#kernel_true V4.Data.covers8C0 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 0 50
#kernel_true V4.Data.covers8C50 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 50 50
#kernel_true V4.Data.covers8C100 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 100 50
#kernel_true V4.Data.covers8C150 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 150 50
#kernel_true V4.Data.covers8C200 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 200 50
#kernel_true V4.Data.covers8C250 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 250 50
#kernel_true V4.Data.covers8C300 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 300 50
#kernel_true V4.Data.covers8C350 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 350 50
#kernel_true V4.Data.covers8C400 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 400 50
#kernel_true V4.Data.covers8C450 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 450 50
#kernel_true V4.Data.covers8C500 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 500 50
#kernel_true V4.Data.covers8C550 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 550 50
#kernel_true V4.Data.covers8C600 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 600 50
#kernel_true V4.Data.covers8C650 : batch (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 650 25
theorem V4.Data.covers8 : Checked (full rt8 750907 1265264) (V4.Net.atN wf) (gp8.efficient (V4.Net.atN ang8)) 675 := ⟨V4.Data.covers8P,(join (join (join (verified V4.Data.covers8C0) (join (verified V4.Data.covers8C50) (verified V4.Data.covers8C100))) (join (join (verified V4.Data.covers8C150) (verified V4.Data.covers8C200)) (join (verified V4.Data.covers8C250) (verified V4.Data.covers8C300)))) (join (join (verified V4.Data.covers8C350) (join (verified V4.Data.covers8C400) (verified V4.Data.covers8C450))) (join (join (verified V4.Data.covers8C500) (verified V4.Data.covers8C550)) (join (verified V4.Data.covers8C600) (verified V4.Data.covers8C650)))))⟩
