import SquareSite.V4.Lazy
import SquareSite.V4.Data.Graph
import SquareSite.V4.Data.Layouts
import SquareSite.V4.Data.Outer4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.ang2 "turn2" 10
#plan V4.Data.rt2 "tile2"
noncomputable def V4.Data.gp2 : Product := ⟨lay,nc4,4,316,10⟩
#kernel_true V4.Data.covers2P : (full rt2 750907 25284).ok
#kernel_true V4.Data.covers2C0 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 0 80
#kernel_true V4.Data.covers2C80 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 80 80
#kernel_true V4.Data.covers2C160 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 160 80
#kernel_true V4.Data.covers2C240 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 240 80
#kernel_true V4.Data.covers2C320 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 320 80
#kernel_true V4.Data.covers2C400 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 400 80
#kernel_true V4.Data.covers2C480 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 480 80
#kernel_true V4.Data.covers2C560 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 560 80
#kernel_true V4.Data.covers2C640 : batch (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 640 35
theorem V4.Data.covers2 : Checked (full rt2 750907 25284) (V4.Net.atN wf) (gp2.efficient (V4.Net.atN ang2)) 675 := ⟨V4.Data.covers2P,(join (join (join (verified V4.Data.covers2C0) (verified V4.Data.covers2C80)) (join (verified V4.Data.covers2C160) (verified V4.Data.covers2C240))) (join (join (verified V4.Data.covers2C320) (verified V4.Data.covers2C400)) (join (verified V4.Data.covers2C480) (join (verified V4.Data.covers2C560) (verified V4.Data.covers2C640)))))⟩
