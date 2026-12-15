import SquareSite.V4.Data.Layer0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#plan V4.Data.hs0 "hs0"
#kernel_true V4.Data.inv0P : (full hs0 761287 761287).ok
#kernel_true V4.Data.inv0C0 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 0 60
#kernel_true V4.Data.inv0C60 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 60 60
#kernel_true V4.Data.inv0C120 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 120 60
#kernel_true V4.Data.inv0C180 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 180 60
#kernel_true V4.Data.inv0C240 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 240 60
#kernel_true V4.Data.inv0C300 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 300 60
#kernel_true V4.Data.inv0C360 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 360 60
#kernel_true V4.Data.inv0C420 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 420 60
#kernel_true V4.Data.inv0C480 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 480 60
#kernel_true V4.Data.inv0C540 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 540 60
#kernel_true V4.Data.inv0C600 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 600 60
#kernel_true V4.Data.inv0C660 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 660 15
#kernel_true V4.Data.inv0C675 : batch (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 675 36
theorem V4.Data.inv0 : Checked (full hs0 761287 761287) (dy0.graph) (mirror dy0.graph flipX true) 711 := ⟨V4.Data.inv0P,(join (join (join (verified V4.Data.inv0C0) (join (verified V4.Data.inv0C60) (verified V4.Data.inv0C120))) (join (verified V4.Data.inv0C180) (join (verified V4.Data.inv0C240) (verified V4.Data.inv0C300)))) (join (join (verified V4.Data.inv0C360) (join (verified V4.Data.inv0C420) (verified V4.Data.inv0C480))) (join (join (verified V4.Data.inv0C540) (verified V4.Data.inv0C600)) (join (verified V4.Data.inv0C660) (verified V4.Data.inv0C675)))))⟩
