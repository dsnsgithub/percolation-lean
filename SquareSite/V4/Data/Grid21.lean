import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer10
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang21 "turn21" 10
#plan V4.Data.rt21 "tile21"
noncomputable def V4.Data.gp21 : Product := ⟨lay,nc10,10,8429,4⟩
#kernel_true V4.Data.covers21P : (full rt21 750907 1259700).ok
#kernel_true V4.Data.covers21C0 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 0 50
#kernel_true V4.Data.covers21C50 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 50 50
#kernel_true V4.Data.covers21C100 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 100 50
#kernel_true V4.Data.covers21C150 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 150 50
#kernel_true V4.Data.covers21C200 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 200 50
#kernel_true V4.Data.covers21C250 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 250 50
#kernel_true V4.Data.covers21C300 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 300 50
#kernel_true V4.Data.covers21C350 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 350 50
#kernel_true V4.Data.covers21C400 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 400 50
#kernel_true V4.Data.covers21C450 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 450 50
#kernel_true V4.Data.covers21C500 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 500 50
#kernel_true V4.Data.covers21C550 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 550 50
#kernel_true V4.Data.covers21C600 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 600 50
#kernel_true V4.Data.covers21C650 : batch (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 650 25
theorem V4.Data.covers21 : Checked (full rt21 750907 1259700) (V4.Net.atN wf) (gp21.efficient (V4.Net.atN ang21)) 675 := ⟨V4.Data.covers21P,(join (join (join (verified V4.Data.covers21C0) (join (verified V4.Data.covers21C50) (verified V4.Data.covers21C100))) (join (join (verified V4.Data.covers21C150) (verified V4.Data.covers21C200)) (join (verified V4.Data.covers21C250) (verified V4.Data.covers21C300)))) (join (join (verified V4.Data.covers21C350) (join (verified V4.Data.covers21C400) (verified V4.Data.covers21C450))) (join (join (verified V4.Data.covers21C500) (verified V4.Data.covers21C550)) (join (verified V4.Data.covers21C600) (verified V4.Data.covers21C650)))))⟩
