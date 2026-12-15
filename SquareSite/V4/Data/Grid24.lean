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
#table V4.Data.ang24 "turn24" 10
#plan V4.Data.rt24 "tile24"
noncomputable def V4.Data.gp24 : Product := ⟨lay,nc10,10,8459,4⟩
#kernel_true V4.Data.covers24P : (full rt24 750907 1259700).ok
#kernel_true V4.Data.covers24C0 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 0 50
#kernel_true V4.Data.covers24C50 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 50 50
#kernel_true V4.Data.covers24C100 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 100 50
#kernel_true V4.Data.covers24C150 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 150 50
#kernel_true V4.Data.covers24C200 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 200 50
#kernel_true V4.Data.covers24C250 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 250 50
#kernel_true V4.Data.covers24C300 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 300 50
#kernel_true V4.Data.covers24C350 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 350 50
#kernel_true V4.Data.covers24C400 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 400 50
#kernel_true V4.Data.covers24C450 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 450 50
#kernel_true V4.Data.covers24C500 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 500 50
#kernel_true V4.Data.covers24C550 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 550 50
#kernel_true V4.Data.covers24C600 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 600 50
#kernel_true V4.Data.covers24C650 : batch (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 650 25
theorem V4.Data.covers24 : Checked (full rt24 750907 1259700) (V4.Net.atN wf) (gp24.efficient (V4.Net.atN ang24)) 675 := ⟨V4.Data.covers24P,(join (join (join (verified V4.Data.covers24C0) (join (verified V4.Data.covers24C50) (verified V4.Data.covers24C100))) (join (join (verified V4.Data.covers24C150) (verified V4.Data.covers24C200)) (join (verified V4.Data.covers24C250) (verified V4.Data.covers24C300)))) (join (join (verified V4.Data.covers24C350) (join (verified V4.Data.covers24C400) (verified V4.Data.covers24C450))) (join (join (verified V4.Data.covers24C500) (verified V4.Data.covers24C550)) (join (verified V4.Data.covers24C600) (verified V4.Data.covers24C650)))))⟩
