import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ11 "all11" 9
#table V4.Data.live11 "valid11" 9
#plan V4.Data.pick11 "trim11"
noncomputable def V4.Data.total11 := db 908922 univ11
noncomputable def V4.Data.nc11 := db 497420 live11

