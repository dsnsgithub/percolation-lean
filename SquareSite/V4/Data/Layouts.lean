import SquareSite.V4.Tile
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.board "layouts" 10
#table V4.Data.os "axis" 10
#plan V4.Data.axes "axisMap"
noncomputable def V4.Data.lay := V4.Net.atN board
noncomputable def V4.Data.directions := V4.Net.atN os
#kernel_true V4.Data.casesOfP : (full axes 8484 65536).ok
#kernel_true V4.Data.casesOfC0 : batch (full axes 8484 65536) (occupied lay) (demand directions) 0 16
theorem V4.Data.casesOf : Checked (full axes 8484 65536) (occupied lay) (demand directions) 16 := ⟨V4.Data.casesOfP,(verified V4.Data.casesOfC0)⟩
