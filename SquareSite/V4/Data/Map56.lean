import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr56 "wr56"
#table V4.Data.wy56 "wy56" 10
#kernel_true V4.Data.wmap56P : (full wr56 761287 750907).ok
#kernel_true V4.Data.wmap56C0 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 0 50
#kernel_true V4.Data.wmap56C50 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 50 50
#kernel_true V4.Data.wmap56C100 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 100 50
#kernel_true V4.Data.wmap56C150 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 150 50
#kernel_true V4.Data.wmap56C200 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 200 50
#kernel_true V4.Data.wmap56C250 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 250 50
#kernel_true V4.Data.wmap56C300 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 300 50
#kernel_true V4.Data.wmap56C350 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 350 50
#kernel_true V4.Data.wmap56C400 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 400 50
#kernel_true V4.Data.wmap56C450 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 450 50
#kernel_true V4.Data.wmap56C500 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 500 50
#kernel_true V4.Data.wmap56C550 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 550 50
#kernel_true V4.Data.wmap56C600 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 600 50
#kernel_true V4.Data.wmap56C650 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 650 25
#kernel_true V4.Data.wmap56C675 : batch (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 675 18
theorem V4.Data.wmap56 : Checked (full wr56 761287 750907) (atN hf) (project 750907 wf wy56 56) 693 := ⟨V4.Data.wmap56P,(join (join (join (verified V4.Data.wmap56C0) (join (verified V4.Data.wmap56C50) (verified V4.Data.wmap56C100))) (join (join (verified V4.Data.wmap56C150) (verified V4.Data.wmap56C200)) (join (verified V4.Data.wmap56C250) (verified V4.Data.wmap56C300)))) (join (join (join (verified V4.Data.wmap56C350) (verified V4.Data.wmap56C400)) (join (verified V4.Data.wmap56C450) (verified V4.Data.wmap56C500))) (join (join (verified V4.Data.wmap56C550) (verified V4.Data.wmap56C600)) (join (verified V4.Data.wmap56C650) (verified V4.Data.wmap56C675)))))⟩
