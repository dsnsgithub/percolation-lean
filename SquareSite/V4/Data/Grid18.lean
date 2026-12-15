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
#table V4.Data.ang18 "turn18" 10
#plan V4.Data.rt18 "tile18"
noncomputable def V4.Data.gp18 : Product := ⟨lay,nc9,9,8324,6⟩
#kernel_true V4.Data.covers18P : (full rt18 750907 1241136).ok
#kernel_true V4.Data.covers18C0 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 0 50
#kernel_true V4.Data.covers18C50 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 50 50
#kernel_true V4.Data.covers18C100 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 100 50
#kernel_true V4.Data.covers18C150 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 150 50
#kernel_true V4.Data.covers18C200 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 200 50
#kernel_true V4.Data.covers18C250 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 250 50
#kernel_true V4.Data.covers18C300 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 300 50
#kernel_true V4.Data.covers18C350 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 350 50
#kernel_true V4.Data.covers18C400 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 400 50
#kernel_true V4.Data.covers18C450 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 450 50
#kernel_true V4.Data.covers18C500 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 500 50
#kernel_true V4.Data.covers18C550 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 550 50
#kernel_true V4.Data.covers18C600 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 600 50
#kernel_true V4.Data.covers18C650 : batch (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 650 25
theorem V4.Data.covers18 : Checked (full rt18 750907 1241136) (V4.Net.atN wf) (gp18.efficient (V4.Net.atN ang18)) 675 := ⟨V4.Data.covers18P,(join (join (join (verified V4.Data.covers18C0) (join (verified V4.Data.covers18C50) (verified V4.Data.covers18C100))) (join (join (verified V4.Data.covers18C150) (verified V4.Data.covers18C200)) (join (verified V4.Data.covers18C250) (verified V4.Data.covers18C300)))) (join (join (verified V4.Data.covers18C350) (join (verified V4.Data.covers18C400) (verified V4.Data.covers18C450))) (join (join (verified V4.Data.covers18C500) (verified V4.Data.covers18C550)) (join (verified V4.Data.covers18C600) (verified V4.Data.covers18C650)))))⟩
