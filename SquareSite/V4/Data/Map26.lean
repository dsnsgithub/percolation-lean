import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr26 "wr26"
#table V4.Data.wy26 "wy26" 10
#kernel_true V4.Data.wmap26P : (full wr26 761287 750907).ok
#kernel_true V4.Data.wmap26C0 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 0 50
#kernel_true V4.Data.wmap26C50 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 50 50
#kernel_true V4.Data.wmap26C100 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 100 50
#kernel_true V4.Data.wmap26C150 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 150 50
#kernel_true V4.Data.wmap26C200 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 200 50
#kernel_true V4.Data.wmap26C250 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 250 50
#kernel_true V4.Data.wmap26C300 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 300 50
#kernel_true V4.Data.wmap26C350 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 350 50
#kernel_true V4.Data.wmap26C400 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 400 50
#kernel_true V4.Data.wmap26C450 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 450 50
#kernel_true V4.Data.wmap26C500 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 500 50
#kernel_true V4.Data.wmap26C550 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 550 50
#kernel_true V4.Data.wmap26C600 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 600 50
#kernel_true V4.Data.wmap26C650 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 650 25
#kernel_true V4.Data.wmap26C675 : batch (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 675 18
theorem V4.Data.wmap26 : Checked (full wr26 761287 750907) (atN hf) (project 750907 wf wy26 26) 693 := ⟨V4.Data.wmap26P,(join (join (join (verified V4.Data.wmap26C0) (join (verified V4.Data.wmap26C50) (verified V4.Data.wmap26C100))) (join (join (verified V4.Data.wmap26C150) (verified V4.Data.wmap26C200)) (join (verified V4.Data.wmap26C250) (verified V4.Data.wmap26C300)))) (join (join (join (verified V4.Data.wmap26C350) (verified V4.Data.wmap26C400)) (join (verified V4.Data.wmap26C450) (verified V4.Data.wmap26C500))) (join (join (verified V4.Data.wmap26C550) (verified V4.Data.wmap26C600)) (join (verified V4.Data.wmap26C650) (verified V4.Data.wmap26C675)))))⟩
