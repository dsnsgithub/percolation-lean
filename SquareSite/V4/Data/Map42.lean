import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr42 "wr42"
#table V4.Data.wy42 "wy42" 10
#kernel_true V4.Data.wmap42P : (full wr42 761287 750907).ok
#kernel_true V4.Data.wmap42C0 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 0 50
#kernel_true V4.Data.wmap42C50 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 50 50
#kernel_true V4.Data.wmap42C100 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 100 50
#kernel_true V4.Data.wmap42C150 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 150 50
#kernel_true V4.Data.wmap42C200 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 200 50
#kernel_true V4.Data.wmap42C250 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 250 50
#kernel_true V4.Data.wmap42C300 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 300 50
#kernel_true V4.Data.wmap42C350 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 350 50
#kernel_true V4.Data.wmap42C400 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 400 50
#kernel_true V4.Data.wmap42C450 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 450 50
#kernel_true V4.Data.wmap42C500 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 500 50
#kernel_true V4.Data.wmap42C550 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 550 50
#kernel_true V4.Data.wmap42C600 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 600 50
#kernel_true V4.Data.wmap42C650 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 650 25
#kernel_true V4.Data.wmap42C675 : batch (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 675 18
theorem V4.Data.wmap42 : Checked (full wr42 761287 750907) (atN hf) (project 750907 wf wy42 42) 693 := ⟨V4.Data.wmap42P,(join (join (join (verified V4.Data.wmap42C0) (join (verified V4.Data.wmap42C50) (verified V4.Data.wmap42C100))) (join (join (verified V4.Data.wmap42C150) (verified V4.Data.wmap42C200)) (join (verified V4.Data.wmap42C250) (verified V4.Data.wmap42C300)))) (join (join (join (verified V4.Data.wmap42C350) (verified V4.Data.wmap42C400)) (join (verified V4.Data.wmap42C450) (verified V4.Data.wmap42C500))) (join (join (verified V4.Data.wmap42C550) (verified V4.Data.wmap42C600)) (join (verified V4.Data.wmap42C650) (verified V4.Data.wmap42C675)))))⟩
