import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ2 "all2" 9
#table V4.Data.live2 "valid2" 9
#plan V4.Data.pick2 "trim2"
noncomputable def V4.Data.total2 := db 6 univ2
noncomputable def V4.Data.nc2 := db 1 live2

