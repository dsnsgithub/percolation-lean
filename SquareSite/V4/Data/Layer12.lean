import SquareSite.V4.DiagramDP
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dg12 "dg12" 10
#table V4.Data.du12 "du12" 11
noncomputable def V4.Data.dy12 : Sheet := ⟨135,V4.Net.atN dg12,atC du12⟩

