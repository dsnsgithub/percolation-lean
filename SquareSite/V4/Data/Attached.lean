import SquareSite.V4.Data.Ct
import SquareSite.V4.Data.Layer0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#plan V4.Data.hc "hc"
#kernel_true V4.Data.gotClausesP : (full hc 200192 761287).ok
#kernel_true V4.Data.gotClausesC0 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 0 64
#kernel_true V4.Data.gotClausesC64 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 64 64
#kernel_true V4.Data.gotClausesC128 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 128 64
#kernel_true V4.Data.gotClausesC192 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 192 64
#kernel_true V4.Data.gotClausesC256 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 256 64
#kernel_true V4.Data.gotClausesC320 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 320 64
#kernel_true V4.Data.gotClausesC384 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 384 64
#kernel_true V4.Data.gotClausesC448 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 448 64
#kernel_true V4.Data.gotClausesC512 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 512 64
#kernel_true V4.Data.gotClausesC576 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 576 64
#kernel_true V4.Data.gotClausesC640 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 640 64
#kernel_true V4.Data.gotClausesC704 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 704 64
#kernel_true V4.Data.gotClausesC768 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 768 64
#kernel_true V4.Data.gotClausesC832 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 832 64
#kernel_true V4.Data.gotClausesC896 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 896 64
#kernel_true V4.Data.gotClausesC960 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 960 64
#kernel_true V4.Data.gotClausesC1024 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1024 64
#kernel_true V4.Data.gotClausesC1088 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1088 64
#kernel_true V4.Data.gotClausesC1152 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1152 64
#kernel_true V4.Data.gotClausesC1216 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1216 64
#kernel_true V4.Data.gotClausesC1280 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1280 64
#kernel_true V4.Data.gotClausesC1344 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1344 64
#kernel_true V4.Data.gotClausesC1408 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1408 64
#kernel_true V4.Data.gotClausesC1472 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1472 64
#kernel_true V4.Data.gotClausesC1536 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1536 64
#kernel_true V4.Data.gotClausesC1600 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1600 64
#kernel_true V4.Data.gotClausesC1664 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1664 64
#kernel_true V4.Data.gotClausesC1728 : batch (full hc 200192 761287) (atC ct) (dy0.labels) 1728 36
theorem V4.Data.gotClauses : Checked (full hc 200192 761287) (atC ct) (dy0.labels) 1764 := ⟨V4.Data.gotClausesP,(join (join (join (join (verified V4.Data.gotClausesC0) (join (verified V4.Data.gotClausesC64) (verified V4.Data.gotClausesC128))) (join (join (verified V4.Data.gotClausesC192) (verified V4.Data.gotClausesC256)) (join (verified V4.Data.gotClausesC320) (verified V4.Data.gotClausesC384)))) (join (join (verified V4.Data.gotClausesC448) (join (verified V4.Data.gotClausesC512) (verified V4.Data.gotClausesC576))) (join (join (verified V4.Data.gotClausesC640) (verified V4.Data.gotClausesC704)) (join (verified V4.Data.gotClausesC768) (verified V4.Data.gotClausesC832))))) (join (join (join (verified V4.Data.gotClausesC896) (join (verified V4.Data.gotClausesC960) (verified V4.Data.gotClausesC1024))) (join (join (verified V4.Data.gotClausesC1088) (verified V4.Data.gotClausesC1152)) (join (verified V4.Data.gotClausesC1216) (verified V4.Data.gotClausesC1280)))) (join (join (verified V4.Data.gotClausesC1344) (join (verified V4.Data.gotClausesC1408) (verified V4.Data.gotClausesC1472))) (join (join (verified V4.Data.gotClausesC1536) (verified V4.Data.gotClausesC1600)) (join (verified V4.Data.gotClausesC1664) (verified V4.Data.gotClausesC1728))))))⟩
