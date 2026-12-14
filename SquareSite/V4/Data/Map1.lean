import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr1 "wr1"
#table V4.Data.wy1 "wy1" 10
#kernel_true V4.Data.wmap1P : (full wr1 761287 750907).ok
#kernel_true V4.Data.wmap1C0 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 0 50
#kernel_true V4.Data.wmap1C50 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 50 50
#kernel_true V4.Data.wmap1C100 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 100 50
#kernel_true V4.Data.wmap1C150 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 150 50
#kernel_true V4.Data.wmap1C200 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 200 50
#kernel_true V4.Data.wmap1C250 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 250 50
#kernel_true V4.Data.wmap1C300 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 300 50
#kernel_true V4.Data.wmap1C350 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 350 50
#kernel_true V4.Data.wmap1C400 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 400 50
#kernel_true V4.Data.wmap1C450 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 450 50
#kernel_true V4.Data.wmap1C500 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 500 50
#kernel_true V4.Data.wmap1C550 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 550 50
#kernel_true V4.Data.wmap1C600 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 600 50
#kernel_true V4.Data.wmap1C650 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 650 25
#kernel_true V4.Data.wmap1C675 : batch (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 675 18
theorem V4.Data.wmap1 : Checked (full wr1 761287 750907) (atN hf) (project 750907 wf wy1 1) 693 := ⟨V4.Data.wmap1P,(join (join (join (verified V4.Data.wmap1C0) (join (verified V4.Data.wmap1C50) (verified V4.Data.wmap1C100))) (join (join (verified V4.Data.wmap1C150) (verified V4.Data.wmap1C200)) (join (verified V4.Data.wmap1C250) (verified V4.Data.wmap1C300)))) (join (join (join (verified V4.Data.wmap1C350) (verified V4.Data.wmap1C400)) (join (verified V4.Data.wmap1C450) (verified V4.Data.wmap1C500))) (join (join (verified V4.Data.wmap1C550) (verified V4.Data.wmap1C600)) (join (verified V4.Data.wmap1C650) (verified V4.Data.wmap1C675)))))⟩
