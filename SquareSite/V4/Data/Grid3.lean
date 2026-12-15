import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang3 "turn3" 10
#plan V4.Data.rt3 "tile3"
noncomputable def V4.Data.gp3 : Product := ⟨lay,nc5,5,1219,11⟩
#kernel_true V4.Data.covers3P : (full rt3 750907 221520).ok
#kernel_true V4.Data.covers3C0 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 0 50
#kernel_true V4.Data.covers3C50 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 50 50
#kernel_true V4.Data.covers3C100 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 100 50
#kernel_true V4.Data.covers3C150 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 150 50
#kernel_true V4.Data.covers3C200 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 200 50
#kernel_true V4.Data.covers3C250 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 250 50
#kernel_true V4.Data.covers3C300 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 300 50
#kernel_true V4.Data.covers3C350 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 350 50
#kernel_true V4.Data.covers3C400 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 400 50
#kernel_true V4.Data.covers3C450 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 450 50
#kernel_true V4.Data.covers3C500 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 500 50
#kernel_true V4.Data.covers3C550 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 550 50
#kernel_true V4.Data.covers3C600 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 600 50
#kernel_true V4.Data.covers3C650 : batch (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 650 25
theorem V4.Data.covers3 : Checked (full rt3 750907 221520) (V4.Net.atN wf) (gp3.efficient (V4.Net.atN ang3)) 675 := ⟨V4.Data.covers3P,(join (join (join (verified V4.Data.covers3C0) (join (verified V4.Data.covers3C50) (verified V4.Data.covers3C100))) (join (join (verified V4.Data.covers3C150) (verified V4.Data.covers3C200)) (join (verified V4.Data.covers3C250) (verified V4.Data.covers3C300)))) (join (join (verified V4.Data.covers3C350) (join (verified V4.Data.covers3C400) (verified V4.Data.covers3C450))) (join (join (verified V4.Data.covers3C500) (verified V4.Data.covers3C550)) (join (verified V4.Data.covers3C600) (verified V4.Data.covers3C650)))))⟩
