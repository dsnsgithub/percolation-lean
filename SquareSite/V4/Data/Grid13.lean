import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer8
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang13 "turn13" 10
#plan V4.Data.rt13 "tile13"
noncomputable def V4.Data.gp13 : Product := ⟨lay,nc8,8,8055,7⟩
#kernel_true V4.Data.covers13P : (full rt13 750907 904904).ok
#kernel_true V4.Data.covers13C0 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 0 50
#kernel_true V4.Data.covers13C50 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 50 50
#kernel_true V4.Data.covers13C100 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 100 50
#kernel_true V4.Data.covers13C150 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 150 50
#kernel_true V4.Data.covers13C200 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 200 50
#kernel_true V4.Data.covers13C250 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 250 50
#kernel_true V4.Data.covers13C300 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 300 50
#kernel_true V4.Data.covers13C350 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 350 50
#kernel_true V4.Data.covers13C400 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 400 50
#kernel_true V4.Data.covers13C450 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 450 50
#kernel_true V4.Data.covers13C500 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 500 50
#kernel_true V4.Data.covers13C550 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 550 50
#kernel_true V4.Data.covers13C600 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 600 50
#kernel_true V4.Data.covers13C650 : batch (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 650 25
theorem V4.Data.covers13 : Checked (full rt13 750907 904904) (V4.Net.atN wf) (gp13.efficient (V4.Net.atN ang13)) 675 := ⟨V4.Data.covers13P,(join (join (join (verified V4.Data.covers13C0) (join (verified V4.Data.covers13C50) (verified V4.Data.covers13C100))) (join (join (verified V4.Data.covers13C150) (verified V4.Data.covers13C200)) (join (verified V4.Data.covers13C250) (verified V4.Data.covers13C300)))) (join (join (verified V4.Data.covers13C350) (join (verified V4.Data.covers13C400) (verified V4.Data.covers13C450))) (join (join (verified V4.Data.covers13C500) (verified V4.Data.covers13C550)) (join (verified V4.Data.covers13C600) (verified V4.Data.covers13C650)))))⟩
