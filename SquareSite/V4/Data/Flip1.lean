import SquareSite.V4.Data.Layer0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#plan V4.Data.hs1 "hs1"
#kernel_true V4.Data.inv1P : (full hs1 761287 761287).ok
#kernel_true V4.Data.inv1C0 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 0 60
#kernel_true V4.Data.inv1C60 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 60 60
#kernel_true V4.Data.inv1C120 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 120 60
#kernel_true V4.Data.inv1C180 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 180 60
#kernel_true V4.Data.inv1C240 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 240 60
#kernel_true V4.Data.inv1C300 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 300 60
#kernel_true V4.Data.inv1C360 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 360 60
#kernel_true V4.Data.inv1C420 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 420 60
#kernel_true V4.Data.inv1C480 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 480 60
#kernel_true V4.Data.inv1C540 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 540 60
#kernel_true V4.Data.inv1C600 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 600 60
#kernel_true V4.Data.inv1C660 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 660 15
#kernel_true V4.Data.inv1C675 : batch (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 675 36
theorem V4.Data.inv1 : Checked (full hs1 761287 761287) (dy0.graph) (mirror dy0.graph flipY false) 711 := ⟨V4.Data.inv1P,(join (join (join (verified V4.Data.inv1C0) (join (verified V4.Data.inv1C60) (verified V4.Data.inv1C120))) (join (verified V4.Data.inv1C180) (join (verified V4.Data.inv1C240) (verified V4.Data.inv1C300)))) (join (join (verified V4.Data.inv1C360) (join (verified V4.Data.inv1C420) (verified V4.Data.inv1C480))) (join (join (verified V4.Data.inv1C540) (verified V4.Data.inv1C600)) (join (verified V4.Data.inv1C660) (verified V4.Data.inv1C675)))))⟩
