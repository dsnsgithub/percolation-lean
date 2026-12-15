import SquareSite.V4.DiagramDP
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dg8 "dg8" 10
#table V4.Data.du8 "du8" 11
noncomputable def V4.Data.dy8 : Sheet := ⟨6262,V4.Net.atN dg8,atC du8⟩

