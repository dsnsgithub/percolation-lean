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
#table V4.Data.ang26 "turn26" 10
#plan V4.Data.rt26 "tile26"
noncomputable def V4.Data.gp26 : Product := ⟨lay,nc11,11,8478,1⟩
#kernel_true V4.Data.covers26P : (full rt26 750907 994840).ok
#kernel_true V4.Data.covers26C0 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 0 50
#kernel_true V4.Data.covers26C50 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 50 50
#kernel_true V4.Data.covers26C100 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 100 50
#kernel_true V4.Data.covers26C150 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 150 50
#kernel_true V4.Data.covers26C200 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 200 50
#kernel_true V4.Data.covers26C250 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 250 50
#kernel_true V4.Data.covers26C300 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 300 50
#kernel_true V4.Data.covers26C350 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 350 50
#kernel_true V4.Data.covers26C400 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 400 50
#kernel_true V4.Data.covers26C450 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 450 50
#kernel_true V4.Data.covers26C500 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 500 50
#kernel_true V4.Data.covers26C550 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 550 50
#kernel_true V4.Data.covers26C600 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 600 50
#kernel_true V4.Data.covers26C650 : batch (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 650 25
theorem V4.Data.covers26 : Checked (full rt26 750907 994840) (V4.Net.atN wf) (gp26.efficient (V4.Net.atN ang26)) 675 := ⟨V4.Data.covers26P,(join (join (join (verified V4.Data.covers26C0) (join (verified V4.Data.covers26C50) (verified V4.Data.covers26C100))) (join (join (verified V4.Data.covers26C150) (verified V4.Data.covers26C200)) (join (verified V4.Data.covers26C250) (verified V4.Data.covers26C300)))) (join (join (verified V4.Data.covers26C350) (join (verified V4.Data.covers26C400) (verified V4.Data.covers26C450))) (join (join (verified V4.Data.covers26C500) (verified V4.Data.covers26C550)) (join (verified V4.Data.covers26C600) (verified V4.Data.covers26C650)))))⟩
