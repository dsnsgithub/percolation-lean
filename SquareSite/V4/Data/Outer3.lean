import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ3 "all3" 9
#table V4.Data.live3 "valid3" 9
#plan V4.Data.pick3 "trim3"
noncomputable def V4.Data.total3 := db 21 univ3
noncomputable def V4.Data.nc3 := db 6 live3

