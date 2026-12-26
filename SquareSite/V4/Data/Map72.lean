import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr72 "wr72"
#table V4.Data.wy72 "wy72" 10
#kernel_true V4.Data.wmap72P : (full wr72 761287 750907).ok
#kernel_true V4.Data.wmap72C0 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 0 50
#kernel_true V4.Data.wmap72C50 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 50 50
#kernel_true V4.Data.wmap72C100 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 100 50
#kernel_true V4.Data.wmap72C150 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 150 50
#kernel_true V4.Data.wmap72C200 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 200 50
#kernel_true V4.Data.wmap72C250 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 250 50
#kernel_true V4.Data.wmap72C300 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 300 50
#kernel_true V4.Data.wmap72C350 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 350 50
#kernel_true V4.Data.wmap72C400 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 400 50
#kernel_true V4.Data.wmap72C450 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 450 50
#kernel_true V4.Data.wmap72C500 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 500 50
#kernel_true V4.Data.wmap72C550 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 550 50
#kernel_true V4.Data.wmap72C600 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 600 50
#kernel_true V4.Data.wmap72C650 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 650 25
#kernel_true V4.Data.wmap72C675 : batch (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 675 18
theorem V4.Data.wmap72 : Checked (full wr72 761287 750907) (atN hf) (project 750907 wf wy72 72) 693 := ⟨V4.Data.wmap72P,(join (join (join (verified V4.Data.wmap72C0) (join (verified V4.Data.wmap72C50) (verified V4.Data.wmap72C100))) (join (join (verified V4.Data.wmap72C150) (verified V4.Data.wmap72C200)) (join (verified V4.Data.wmap72C250) (verified V4.Data.wmap72C300)))) (join (join (join (verified V4.Data.wmap72C350) (verified V4.Data.wmap72C400)) (join (verified V4.Data.wmap72C450) (verified V4.Data.wmap72C500))) (join (join (verified V4.Data.wmap72C550) (verified V4.Data.wmap72C600)) (join (verified V4.Data.wmap72C650) (verified V4.Data.wmap72C675)))))⟩
