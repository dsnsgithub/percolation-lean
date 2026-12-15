import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr43 "wr43"
#table V4.Data.wy43 "wy43" 10
#kernel_true V4.Data.wmap43P : (full wr43 761287 750907).ok
#kernel_true V4.Data.wmap43C0 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 0 50
#kernel_true V4.Data.wmap43C50 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 50 50
#kernel_true V4.Data.wmap43C100 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 100 50
#kernel_true V4.Data.wmap43C150 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 150 50
#kernel_true V4.Data.wmap43C200 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 200 50
#kernel_true V4.Data.wmap43C250 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 250 50
#kernel_true V4.Data.wmap43C300 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 300 50
#kernel_true V4.Data.wmap43C350 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 350 50
#kernel_true V4.Data.wmap43C400 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 400 50
#kernel_true V4.Data.wmap43C450 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 450 50
#kernel_true V4.Data.wmap43C500 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 500 50
#kernel_true V4.Data.wmap43C550 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 550 50
#kernel_true V4.Data.wmap43C600 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 600 50
#kernel_true V4.Data.wmap43C650 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 650 25
#kernel_true V4.Data.wmap43C675 : batch (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 675 18
theorem V4.Data.wmap43 : Checked (full wr43 761287 750907) (atN hf) (project 750907 wf wy43 43) 693 := ⟨V4.Data.wmap43P,(join (join (join (verified V4.Data.wmap43C0) (join (verified V4.Data.wmap43C50) (verified V4.Data.wmap43C100))) (join (join (verified V4.Data.wmap43C150) (verified V4.Data.wmap43C200)) (join (verified V4.Data.wmap43C250) (verified V4.Data.wmap43C300)))) (join (join (join (verified V4.Data.wmap43C350) (verified V4.Data.wmap43C400)) (join (verified V4.Data.wmap43C450) (verified V4.Data.wmap43C500))) (join (join (verified V4.Data.wmap43C550) (verified V4.Data.wmap43C600)) (join (verified V4.Data.wmap43C650) (verified V4.Data.wmap43C675)))))⟩
