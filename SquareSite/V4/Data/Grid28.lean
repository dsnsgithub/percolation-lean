import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer11
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang28 "turn28" 10
#plan V4.Data.rt28 "tile28"
noncomputable def V4.Data.gp28 : Product := ⟨lay,nc11,11,8482,0⟩
#kernel_true V4.Data.covers28P : (full rt28 750907 497420).ok
#kernel_true V4.Data.covers28C0 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 0 50
#kernel_true V4.Data.covers28C50 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 50 50
#kernel_true V4.Data.covers28C100 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 100 50
#kernel_true V4.Data.covers28C150 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 150 50
#kernel_true V4.Data.covers28C200 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 200 50
#kernel_true V4.Data.covers28C250 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 250 50
#kernel_true V4.Data.covers28C300 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 300 50
#kernel_true V4.Data.covers28C350 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 350 50
#kernel_true V4.Data.covers28C400 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 400 50
#kernel_true V4.Data.covers28C450 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 450 50
#kernel_true V4.Data.covers28C500 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 500 50
#kernel_true V4.Data.covers28C550 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 550 50
#kernel_true V4.Data.covers28C600 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 600 50
#kernel_true V4.Data.covers28C650 : batch (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 650 25
theorem V4.Data.covers28 : Checked (full rt28 750907 497420) (V4.Net.atN wf) (gp28.efficient (V4.Net.atN ang28)) 675 := ⟨V4.Data.covers28P,(join (join (join (verified V4.Data.covers28C0) (join (verified V4.Data.covers28C50) (verified V4.Data.covers28C100))) (join (join (verified V4.Data.covers28C150) (verified V4.Data.covers28C200)) (join (verified V4.Data.covers28C250) (verified V4.Data.covers28C300)))) (join (join (verified V4.Data.covers28C350) (join (verified V4.Data.covers28C400) (verified V4.Data.covers28C450))) (join (join (verified V4.Data.covers28C500) (verified V4.Data.covers28C550)) (join (verified V4.Data.covers28C600) (verified V4.Data.covers28C650)))))⟩
