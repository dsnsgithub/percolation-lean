import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer7
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang7 "turn7" 10
#plan V4.Data.rt7 "tile7"
noncomputable def V4.Data.gp7 : Product := ⟨lay,nc7,7,6687,10⟩
#kernel_true V4.Data.covers7P : (full rt7 750907 1157156).ok
#kernel_true V4.Data.covers7C0 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 0 50
#kernel_true V4.Data.covers7C50 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 50 50
#kernel_true V4.Data.covers7C100 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 100 50
#kernel_true V4.Data.covers7C150 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 150 50
#kernel_true V4.Data.covers7C200 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 200 50
#kernel_true V4.Data.covers7C250 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 250 50
#kernel_true V4.Data.covers7C300 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 300 50
#kernel_true V4.Data.covers7C350 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 350 50
#kernel_true V4.Data.covers7C400 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 400 50
#kernel_true V4.Data.covers7C450 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 450 50
#kernel_true V4.Data.covers7C500 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 500 50
#kernel_true V4.Data.covers7C550 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 550 50
#kernel_true V4.Data.covers7C600 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 600 50
#kernel_true V4.Data.covers7C650 : batch (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 650 25
theorem V4.Data.covers7 : Checked (full rt7 750907 1157156) (V4.Net.atN wf) (gp7.efficient (V4.Net.atN ang7)) 675 := ⟨V4.Data.covers7P,(join (join (join (verified V4.Data.covers7C0) (join (verified V4.Data.covers7C50) (verified V4.Data.covers7C100))) (join (join (verified V4.Data.covers7C150) (verified V4.Data.covers7C200)) (join (verified V4.Data.covers7C250) (verified V4.Data.covers7C300)))) (join (join (verified V4.Data.covers7C350) (join (verified V4.Data.covers7C400) (verified V4.Data.covers7C450))) (join (join (verified V4.Data.covers7C500) (verified V4.Data.covers7C550)) (join (verified V4.Data.covers7C600) (verified V4.Data.covers7C650)))))⟩
