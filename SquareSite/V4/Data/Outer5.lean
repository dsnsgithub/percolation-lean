import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ5 "all5" 9
#table V4.Data.live5 "valid5" 9
#plan V4.Data.pick5 "trim5"
noncomputable def V4.Data.total5 := db 288 univ5
noncomputable def V4.Data.nc5 := db 120 live5

