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
#table V4.Data.ang5 "turn5" 10
#plan V4.Data.rt5 "tile5"
noncomputable def V4.Data.gp5 : Product := ⟨lay,nc7,7,5419,10⟩
#kernel_true V4.Data.covers5P : (full rt5 750907 1269268).ok
#kernel_true V4.Data.covers5C0 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 0 50
#kernel_true V4.Data.covers5C50 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 50 50
#kernel_true V4.Data.covers5C100 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 100 50
#kernel_true V4.Data.covers5C150 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 150 50
#kernel_true V4.Data.covers5C200 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 200 50
#kernel_true V4.Data.covers5C250 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 250 50
#kernel_true V4.Data.covers5C300 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 300 50
#kernel_true V4.Data.covers5C350 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 350 50
#kernel_true V4.Data.covers5C400 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 400 50
#kernel_true V4.Data.covers5C450 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 450 50
#kernel_true V4.Data.covers5C500 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 500 50
#kernel_true V4.Data.covers5C550 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 550 50
#kernel_true V4.Data.covers5C600 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 600 50
#kernel_true V4.Data.covers5C650 : batch (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 650 25
theorem V4.Data.covers5 : Checked (full rt5 750907 1269268) (V4.Net.atN wf) (gp5.efficient (V4.Net.atN ang5)) 675 := ⟨V4.Data.covers5P,(join (join (join (verified V4.Data.covers5C0) (join (verified V4.Data.covers5C50) (verified V4.Data.covers5C100))) (join (join (verified V4.Data.covers5C150) (verified V4.Data.covers5C200)) (join (verified V4.Data.covers5C250) (verified V4.Data.covers5C300)))) (join (join (verified V4.Data.covers5C350) (join (verified V4.Data.covers5C400) (verified V4.Data.covers5C450))) (join (join (verified V4.Data.covers5C500) (verified V4.Data.covers5C550)) (join (verified V4.Data.covers5C600) (verified V4.Data.covers5C650)))))⟩
