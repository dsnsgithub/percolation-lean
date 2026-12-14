import SquareSite.V4.Data.Layer0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#kernel_true V4.Data.increasing : sorted dy0
#kernel_true V4.Data.leading : firstEmpty dy0.graph

