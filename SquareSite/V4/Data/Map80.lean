import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr80 "wr80"
#table V4.Data.wy80 "wy80" 10
#kernel_true V4.Data.wmap80P : (full wr80 761287 750907).ok
#kernel_true V4.Data.wmap80C0 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 0 50
#kernel_true V4.Data.wmap80C50 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 50 50
#kernel_true V4.Data.wmap80C100 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 100 50
#kernel_true V4.Data.wmap80C150 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 150 50
#kernel_true V4.Data.wmap80C200 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 200 50
#kernel_true V4.Data.wmap80C250 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 250 50
#kernel_true V4.Data.wmap80C300 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 300 50
#kernel_true V4.Data.wmap80C350 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 350 50
#kernel_true V4.Data.wmap80C400 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 400 50
#kernel_true V4.Data.wmap80C450 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 450 50
#kernel_true V4.Data.wmap80C500 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 500 50
#kernel_true V4.Data.wmap80C550 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 550 50
#kernel_true V4.Data.wmap80C600 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 600 50
#kernel_true V4.Data.wmap80C650 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 650 25
#kernel_true V4.Data.wmap80C675 : batch (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 675 18
theorem V4.Data.wmap80 : Checked (full wr80 761287 750907) (atN hf) (project 750907 wf wy80 80) 693 := ⟨V4.Data.wmap80P,(join (join (join (verified V4.Data.wmap80C0) (join (verified V4.Data.wmap80C50) (verified V4.Data.wmap80C100))) (join (join (verified V4.Data.wmap80C150) (verified V4.Data.wmap80C200)) (join (verified V4.Data.wmap80C250) (verified V4.Data.wmap80C300)))) (join (join (join (verified V4.Data.wmap80C350) (verified V4.Data.wmap80C400)) (join (verified V4.Data.wmap80C450) (verified V4.Data.wmap80C500))) (join (join (verified V4.Data.wmap80C550) (verified V4.Data.wmap80C600)) (join (verified V4.Data.wmap80C650) (verified V4.Data.wmap80C675)))))⟩
