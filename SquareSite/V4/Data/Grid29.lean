import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang29 "turn29" 10
#plan V4.Data.rt29 "tile29"
noncomputable def V4.Data.gp29 : Product := ⟨lay,nc12,12,8483,0⟩
#kernel_true V4.Data.covers29P : (full rt29 750907 1961256).ok
#kernel_true V4.Data.covers29C0 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 0 25
#kernel_true V4.Data.covers29C25 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 25 25
#kernel_true V4.Data.covers29C50 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 50 25
#kernel_true V4.Data.covers29C75 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 75 25
#kernel_true V4.Data.covers29C100 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 100 25
#kernel_true V4.Data.covers29C125 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 125 25
#kernel_true V4.Data.covers29C150 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 150 25
#kernel_true V4.Data.covers29C175 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 175 25
#kernel_true V4.Data.covers29C200 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 200 25
#kernel_true V4.Data.covers29C225 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 225 25
#kernel_true V4.Data.covers29C250 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 250 25
#kernel_true V4.Data.covers29C275 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 275 25
#kernel_true V4.Data.covers29C300 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 300 25
#kernel_true V4.Data.covers29C325 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 325 25
#kernel_true V4.Data.covers29C350 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 350 25
#kernel_true V4.Data.covers29C375 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 375 25
#kernel_true V4.Data.covers29C400 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 400 25
#kernel_true V4.Data.covers29C425 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 425 25
#kernel_true V4.Data.covers29C450 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 450 25
#kernel_true V4.Data.covers29C475 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 475 25
#kernel_true V4.Data.covers29C500 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 500 25
#kernel_true V4.Data.covers29C525 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 525 25
#kernel_true V4.Data.covers29C550 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 550 25
#kernel_true V4.Data.covers29C575 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 575 25
#kernel_true V4.Data.covers29C600 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 600 25
#kernel_true V4.Data.covers29C625 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 625 25
#kernel_true V4.Data.covers29C650 : batch (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 650 25
theorem V4.Data.covers29 : Checked (full rt29 750907 1961256) (V4.Net.atN wf) (gp29.efficient (V4.Net.atN ang29)) 675 := ⟨V4.Data.covers29P,(join (join (join (join (verified V4.Data.covers29C0) (join (verified V4.Data.covers29C25) (verified V4.Data.covers29C50))) (join (verified V4.Data.covers29C75) (join (verified V4.Data.covers29C100) (verified V4.Data.covers29C125)))) (join (join (verified V4.Data.covers29C150) (join (verified V4.Data.covers29C175) (verified V4.Data.covers29C200))) (join (join (verified V4.Data.covers29C225) (verified V4.Data.covers29C250)) (join (verified V4.Data.covers29C275) (verified V4.Data.covers29C300))))) (join (join (join (verified V4.Data.covers29C325) (join (verified V4.Data.covers29C350) (verified V4.Data.covers29C375))) (join (join (verified V4.Data.covers29C400) (verified V4.Data.covers29C425)) (join (verified V4.Data.covers29C450) (verified V4.Data.covers29C475)))) (join (join (verified V4.Data.covers29C500) (join (verified V4.Data.covers29C525) (verified V4.Data.covers29C550))) (join (join (verified V4.Data.covers29C575) (verified V4.Data.covers29C600)) (join (verified V4.Data.covers29C625) (verified V4.Data.covers29C650))))))⟩
