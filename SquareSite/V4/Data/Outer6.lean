import SquareSite.V4.Frontier
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
#table V4.Data.univ6 "all6" 9
#table V4.Data.live6 "valid6" 9
#plan V4.Data.pick6 "trim6"
noncomputable def V4.Data.total6 := db 1089 univ6
noncomputable def V4.Data.nc6 := db 495 live6

