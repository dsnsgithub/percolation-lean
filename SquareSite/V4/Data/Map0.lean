import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr0 "wr0"
#table V4.Data.wy0 "wy0" 10
#kernel_true V4.Data.wmap0P : (full wr0 761287 750907).ok
#kernel_true V4.Data.wmap0C0 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 0 50
#kernel_true V4.Data.wmap0C50 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 50 50
#kernel_true V4.Data.wmap0C100 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 100 50
#kernel_true V4.Data.wmap0C150 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 150 50
#kernel_true V4.Data.wmap0C200 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 200 50
#kernel_true V4.Data.wmap0C250 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 250 50
#kernel_true V4.Data.wmap0C300 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 300 50
#kernel_true V4.Data.wmap0C350 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 350 50
#kernel_true V4.Data.wmap0C400 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 400 50
#kernel_true V4.Data.wmap0C450 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 450 50
#kernel_true V4.Data.wmap0C500 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 500 50
#kernel_true V4.Data.wmap0C550 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 550 50
#kernel_true V4.Data.wmap0C600 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 600 50
#kernel_true V4.Data.wmap0C650 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 650 25
#kernel_true V4.Data.wmap0C675 : batch (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 675 18
theorem V4.Data.wmap0 : Checked (full wr0 761287 750907) (atN hf) (project 750907 wf wy0 0) 693 := ⟨V4.Data.wmap0P,(join (join (join (verified V4.Data.wmap0C0) (join (verified V4.Data.wmap0C50) (verified V4.Data.wmap0C100))) (join (join (verified V4.Data.wmap0C150) (verified V4.Data.wmap0C200)) (join (verified V4.Data.wmap0C250) (verified V4.Data.wmap0C300)))) (join (join (join (verified V4.Data.wmap0C350) (verified V4.Data.wmap0C400)) (join (verified V4.Data.wmap0C450) (verified V4.Data.wmap0C500))) (join (join (verified V4.Data.wmap0C550) (verified V4.Data.wmap0C600)) (join (verified V4.Data.wmap0C650) (verified V4.Data.wmap0C675)))))⟩
