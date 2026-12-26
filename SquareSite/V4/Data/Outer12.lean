import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ12 "all12" 9
#table V4.Data.live12 "valid12" 9
#plan V4.Data.pick12 "trim12"
noncomputable def V4.Data.total12 := db 3521346 univ12
noncomputable def V4.Data.nc12 := db 1961256 live12

