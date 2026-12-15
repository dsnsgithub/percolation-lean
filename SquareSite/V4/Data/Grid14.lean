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
#table V4.Data.ang14 "turn14" 10
#plan V4.Data.rt14 "tile14"
noncomputable def V4.Data.gp14 : Product := ⟨lay,nc9,9,8168,6⟩
#kernel_true V4.Data.covers14P : (full rt14 750907 1241136).ok
#kernel_true V4.Data.covers14C0 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 0 50
#kernel_true V4.Data.covers14C50 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 50 50
#kernel_true V4.Data.covers14C100 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 100 50
#kernel_true V4.Data.covers14C150 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 150 50
#kernel_true V4.Data.covers14C200 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 200 50
#kernel_true V4.Data.covers14C250 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 250 50
#kernel_true V4.Data.covers14C300 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 300 50
#kernel_true V4.Data.covers14C350 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 350 50
#kernel_true V4.Data.covers14C400 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 400 50
#kernel_true V4.Data.covers14C450 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 450 50
#kernel_true V4.Data.covers14C500 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 500 50
#kernel_true V4.Data.covers14C550 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 550 50
#kernel_true V4.Data.covers14C600 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 600 50
#kernel_true V4.Data.covers14C650 : batch (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 650 25
theorem V4.Data.covers14 : Checked (full rt14 750907 1241136) (V4.Net.atN wf) (gp14.efficient (V4.Net.atN ang14)) 675 := ⟨V4.Data.covers14P,(join (join (join (verified V4.Data.covers14C0) (join (verified V4.Data.covers14C50) (verified V4.Data.covers14C100))) (join (join (verified V4.Data.covers14C150) (verified V4.Data.covers14C200)) (join (verified V4.Data.covers14C250) (verified V4.Data.covers14C300)))) (join (join (verified V4.Data.covers14C350) (join (verified V4.Data.covers14C400) (verified V4.Data.covers14C450))) (join (join (verified V4.Data.covers14C500) (verified V4.Data.covers14C550)) (join (verified V4.Data.covers14C600) (verified V4.Data.covers14C650)))))⟩
