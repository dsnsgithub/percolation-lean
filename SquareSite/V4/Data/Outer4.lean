import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ4 "all4" 9
#table V4.Data.live4 "valid4" 9
#plan V4.Data.pick4 "trim4"
noncomputable def V4.Data.total4 := db 77 univ4
noncomputable def V4.Data.nc4 := db 28 live4

