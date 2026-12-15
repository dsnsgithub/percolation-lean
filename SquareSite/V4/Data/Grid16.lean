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
#table V4.Data.ang16 "turn16" 10
#plan V4.Data.rt16 "tile16"
noncomputable def V4.Data.gp16 : Product := ⟨lay,nc9,9,8246,6⟩
#kernel_true V4.Data.covers16P : (full rt16 750907 1241136).ok
#kernel_true V4.Data.covers16C0 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 0 50
#kernel_true V4.Data.covers16C50 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 50 50
#kernel_true V4.Data.covers16C100 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 100 50
#kernel_true V4.Data.covers16C150 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 150 50
#kernel_true V4.Data.covers16C200 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 200 50
#kernel_true V4.Data.covers16C250 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 250 50
#kernel_true V4.Data.covers16C300 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 300 50
#kernel_true V4.Data.covers16C350 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 350 50
#kernel_true V4.Data.covers16C400 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 400 50
#kernel_true V4.Data.covers16C450 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 450 50
#kernel_true V4.Data.covers16C500 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 500 50
#kernel_true V4.Data.covers16C550 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 550 50
#kernel_true V4.Data.covers16C600 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 600 50
#kernel_true V4.Data.covers16C650 : batch (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 650 25
theorem V4.Data.covers16 : Checked (full rt16 750907 1241136) (V4.Net.atN wf) (gp16.efficient (V4.Net.atN ang16)) 675 := ⟨V4.Data.covers16P,(join (join (join (verified V4.Data.covers16C0) (join (verified V4.Data.covers16C50) (verified V4.Data.covers16C100))) (join (join (verified V4.Data.covers16C150) (verified V4.Data.covers16C200)) (join (verified V4.Data.covers16C250) (verified V4.Data.covers16C300)))) (join (join (verified V4.Data.covers16C350) (join (verified V4.Data.covers16C400) (verified V4.Data.covers16C450))) (join (join (verified V4.Data.covers16C500) (verified V4.Data.covers16C550)) (join (verified V4.Data.covers16C600) (verified V4.Data.covers16C650)))))⟩
