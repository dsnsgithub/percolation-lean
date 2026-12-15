import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ8 "all8" 9
#table V4.Data.live8 "valid8" 9
#plan V4.Data.pick8 "trim8"
noncomputable def V4.Data.total8 := db 15873 univ8
noncomputable def V4.Data.nc8 := db 8008 live8

