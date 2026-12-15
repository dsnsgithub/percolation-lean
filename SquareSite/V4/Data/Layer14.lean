import SquareSite.V4.DiagramDP
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dg14 "dg14" 10
#table V4.Data.du14 "du14" 11
noncomputable def V4.Data.dy14 : Sheet := ⟨7,V4.Net.atN dg14,atC du14⟩
#kernel_true V4.Data.dyLast : complete dy14.graph dy14.counts 1728

