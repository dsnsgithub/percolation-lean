import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr4 "wr4"
#table V4.Data.wy4 "wy4" 10
#kernel_true V4.Data.wmap4P : (full wr4 761287 750907).ok
#kernel_true V4.Data.wmap4C0 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 0 50
#kernel_true V4.Data.wmap4C50 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 50 50
#kernel_true V4.Data.wmap4C100 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 100 50
#kernel_true V4.Data.wmap4C150 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 150 50
#kernel_true V4.Data.wmap4C200 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 200 50
#kernel_true V4.Data.wmap4C250 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 250 50
#kernel_true V4.Data.wmap4C300 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 300 50
#kernel_true V4.Data.wmap4C350 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 350 50
#kernel_true V4.Data.wmap4C400 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 400 50
#kernel_true V4.Data.wmap4C450 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 450 50
#kernel_true V4.Data.wmap4C500 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 500 50
#kernel_true V4.Data.wmap4C550 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 550 50
#kernel_true V4.Data.wmap4C600 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 600 50
#kernel_true V4.Data.wmap4C650 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 650 25
#kernel_true V4.Data.wmap4C675 : batch (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 675 18
theorem V4.Data.wmap4 : Checked (full wr4 761287 750907) (atN hf) (project 750907 wf wy4 4) 693 := ⟨V4.Data.wmap4P,(join (join (join (verified V4.Data.wmap4C0) (join (verified V4.Data.wmap4C50) (verified V4.Data.wmap4C100))) (join (join (verified V4.Data.wmap4C150) (verified V4.Data.wmap4C200)) (join (verified V4.Data.wmap4C250) (verified V4.Data.wmap4C300)))) (join (join (join (verified V4.Data.wmap4C350) (verified V4.Data.wmap4C400)) (join (verified V4.Data.wmap4C450) (verified V4.Data.wmap4C500))) (join (join (verified V4.Data.wmap4C550) (verified V4.Data.wmap4C600)) (join (verified V4.Data.wmap4C650) (verified V4.Data.wmap4C675)))))⟩
