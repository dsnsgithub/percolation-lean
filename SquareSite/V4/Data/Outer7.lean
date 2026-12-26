import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ7 "all7" 9
#table V4.Data.live7 "valid7" 9
#plan V4.Data.pick7 "trim7"
noncomputable def V4.Data.total7 := db 4147 univ7
noncomputable def V4.Data.nc7 := db 2002 live7

