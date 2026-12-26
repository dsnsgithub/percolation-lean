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
#table V4.Data.ang22 "turn22" 10
#plan V4.Data.rt22 "tile22"
noncomputable def V4.Data.gp22 : Product := ⟨lay,nc10,10,8439,4⟩
#kernel_true V4.Data.covers22P : (full rt22 750907 1259700).ok
#kernel_true V4.Data.covers22C0 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 0 50
#kernel_true V4.Data.covers22C50 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 50 50
#kernel_true V4.Data.covers22C100 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 100 50
#kernel_true V4.Data.covers22C150 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 150 50
#kernel_true V4.Data.covers22C200 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 200 50
#kernel_true V4.Data.covers22C250 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 250 50
#kernel_true V4.Data.covers22C300 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 300 50
#kernel_true V4.Data.covers22C350 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 350 50
#kernel_true V4.Data.covers22C400 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 400 50
#kernel_true V4.Data.covers22C450 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 450 50
#kernel_true V4.Data.covers22C500 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 500 50
#kernel_true V4.Data.covers22C550 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 550 50
#kernel_true V4.Data.covers22C600 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 600 50
#kernel_true V4.Data.covers22C650 : batch (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 650 25
theorem V4.Data.covers22 : Checked (full rt22 750907 1259700) (V4.Net.atN wf) (gp22.efficient (V4.Net.atN ang22)) 675 := ⟨V4.Data.covers22P,(join (join (join (verified V4.Data.covers22C0) (join (verified V4.Data.covers22C50) (verified V4.Data.covers22C100))) (join (join (verified V4.Data.covers22C150) (verified V4.Data.covers22C200)) (join (verified V4.Data.covers22C250) (verified V4.Data.covers22C300)))) (join (join (verified V4.Data.covers22C350) (join (verified V4.Data.covers22C400) (verified V4.Data.covers22C450))) (join (join (verified V4.Data.covers22C500) (verified V4.Data.covers22C550)) (join (verified V4.Data.covers22C600) (verified V4.Data.covers22C650)))))⟩
