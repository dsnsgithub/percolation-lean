import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr50 "wr50"
#table V4.Data.wy50 "wy50" 10
#kernel_true V4.Data.wmap50P : (full wr50 761287 750907).ok
#kernel_true V4.Data.wmap50C0 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 0 50
#kernel_true V4.Data.wmap50C50 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 50 50
#kernel_true V4.Data.wmap50C100 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 100 50
#kernel_true V4.Data.wmap50C150 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 150 50
#kernel_true V4.Data.wmap50C200 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 200 50
#kernel_true V4.Data.wmap50C250 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 250 50
#kernel_true V4.Data.wmap50C300 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 300 50
#kernel_true V4.Data.wmap50C350 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 350 50
#kernel_true V4.Data.wmap50C400 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 400 50
#kernel_true V4.Data.wmap50C450 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 450 50
#kernel_true V4.Data.wmap50C500 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 500 50
#kernel_true V4.Data.wmap50C550 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 550 50
#kernel_true V4.Data.wmap50C600 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 600 50
#kernel_true V4.Data.wmap50C650 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 650 25
#kernel_true V4.Data.wmap50C675 : batch (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 675 18
theorem V4.Data.wmap50 : Checked (full wr50 761287 750907) (atN hf) (project 750907 wf wy50 50) 693 := ⟨V4.Data.wmap50P,(join (join (join (verified V4.Data.wmap50C0) (join (verified V4.Data.wmap50C50) (verified V4.Data.wmap50C100))) (join (join (verified V4.Data.wmap50C150) (verified V4.Data.wmap50C200)) (join (verified V4.Data.wmap50C250) (verified V4.Data.wmap50C300)))) (join (join (join (verified V4.Data.wmap50C350) (verified V4.Data.wmap50C400)) (join (verified V4.Data.wmap50C450) (verified V4.Data.wmap50C500))) (join (join (verified V4.Data.wmap50C550) (verified V4.Data.wmap50C600)) (join (verified V4.Data.wmap50C650) (verified V4.Data.wmap50C675)))))⟩
