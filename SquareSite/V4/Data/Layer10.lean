import SquareSite.V4.DiagramDP
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dg10 "dg10" 10
#table V4.Data.du10 "du10" 11
noncomputable def V4.Data.dy10 : Sheet := ⟨1342,V4.Net.atN dg10,atC du10⟩

