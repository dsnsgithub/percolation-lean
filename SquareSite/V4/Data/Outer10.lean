import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ10 "all10" 9
#table V4.Data.live10 "valid10" 9
#plan V4.Data.pick10 "trim10"
noncomputable def V4.Data.total10 := db 235144 univ10
noncomputable def V4.Data.nc10 := db 125970 live10

