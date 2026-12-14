import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr32 "wr32"
#table V4.Data.wy32 "wy32" 10
#kernel_true V4.Data.wmap32P : (full wr32 761287 750907).ok
#kernel_true V4.Data.wmap32C0 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 0 50
#kernel_true V4.Data.wmap32C50 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 50 50
#kernel_true V4.Data.wmap32C100 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 100 50
#kernel_true V4.Data.wmap32C150 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 150 50
#kernel_true V4.Data.wmap32C200 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 200 50
#kernel_true V4.Data.wmap32C250 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 250 50
#kernel_true V4.Data.wmap32C300 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 300 50
#kernel_true V4.Data.wmap32C350 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 350 50
#kernel_true V4.Data.wmap32C400 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 400 50
#kernel_true V4.Data.wmap32C450 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 450 50
#kernel_true V4.Data.wmap32C500 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 500 50
#kernel_true V4.Data.wmap32C550 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 550 50
#kernel_true V4.Data.wmap32C600 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 600 50
#kernel_true V4.Data.wmap32C650 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 650 25
#kernel_true V4.Data.wmap32C675 : batch (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 675 18
theorem V4.Data.wmap32 : Checked (full wr32 761287 750907) (atN hf) (project 750907 wf wy32 32) 693 := ⟨V4.Data.wmap32P,(join (join (join (verified V4.Data.wmap32C0) (join (verified V4.Data.wmap32C50) (verified V4.Data.wmap32C100))) (join (join (verified V4.Data.wmap32C150) (verified V4.Data.wmap32C200)) (join (verified V4.Data.wmap32C250) (verified V4.Data.wmap32C300)))) (join (join (join (verified V4.Data.wmap32C350) (verified V4.Data.wmap32C400)) (join (verified V4.Data.wmap32C450) (verified V4.Data.wmap32C500))) (join (join (verified V4.Data.wmap32C550) (verified V4.Data.wmap32C600)) (join (verified V4.Data.wmap32C650) (verified V4.Data.wmap32C675)))))⟩
