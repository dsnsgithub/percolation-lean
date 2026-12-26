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
#table V4.Data.ang23 "turn23" 10
#plan V4.Data.rt23 "tile23"
noncomputable def V4.Data.gp23 : Product := ⟨lay,nc10,10,8449,4⟩
#kernel_true V4.Data.covers23P : (full rt23 750907 1259700).ok
#kernel_true V4.Data.covers23C0 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 0 50
#kernel_true V4.Data.covers23C50 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 50 50
#kernel_true V4.Data.covers23C100 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 100 50
#kernel_true V4.Data.covers23C150 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 150 50
#kernel_true V4.Data.covers23C200 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 200 50
#kernel_true V4.Data.covers23C250 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 250 50
#kernel_true V4.Data.covers23C300 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 300 50
#kernel_true V4.Data.covers23C350 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 350 50
#kernel_true V4.Data.covers23C400 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 400 50
#kernel_true V4.Data.covers23C450 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 450 50
#kernel_true V4.Data.covers23C500 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 500 50
#kernel_true V4.Data.covers23C550 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 550 50
#kernel_true V4.Data.covers23C600 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 600 50
#kernel_true V4.Data.covers23C650 : batch (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 650 25
theorem V4.Data.covers23 : Checked (full rt23 750907 1259700) (V4.Net.atN wf) (gp23.efficient (V4.Net.atN ang23)) 675 := ⟨V4.Data.covers23P,(join (join (join (verified V4.Data.covers23C0) (join (verified V4.Data.covers23C50) (verified V4.Data.covers23C100))) (join (join (verified V4.Data.covers23C150) (verified V4.Data.covers23C200)) (join (verified V4.Data.covers23C250) (verified V4.Data.covers23C300)))) (join (join (verified V4.Data.covers23C350) (join (verified V4.Data.covers23C400) (verified V4.Data.covers23C450))) (join (join (verified V4.Data.covers23C500) (verified V4.Data.covers23C550)) (join (verified V4.Data.covers23C600) (verified V4.Data.covers23C650)))))⟩
