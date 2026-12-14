import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr103 "wr103"
#table V4.Data.wy103 "wy103" 10
#kernel_true V4.Data.wmap103P : (full wr103 761287 750907).ok
#kernel_true V4.Data.wmap103C0 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 0 50
#kernel_true V4.Data.wmap103C50 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 50 50
#kernel_true V4.Data.wmap103C100 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 100 50
#kernel_true V4.Data.wmap103C150 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 150 50
#kernel_true V4.Data.wmap103C200 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 200 50
#kernel_true V4.Data.wmap103C250 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 250 50
#kernel_true V4.Data.wmap103C300 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 300 50
#kernel_true V4.Data.wmap103C350 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 350 50
#kernel_true V4.Data.wmap103C400 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 400 50
#kernel_true V4.Data.wmap103C450 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 450 50
#kernel_true V4.Data.wmap103C500 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 500 50
#kernel_true V4.Data.wmap103C550 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 550 50
#kernel_true V4.Data.wmap103C600 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 600 50
#kernel_true V4.Data.wmap103C650 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 650 25
#kernel_true V4.Data.wmap103C675 : batch (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 675 18
theorem V4.Data.wmap103 : Checked (full wr103 761287 750907) (atN hf) (project 750907 wf wy103 103) 693 := ⟨V4.Data.wmap103P,(join (join (join (verified V4.Data.wmap103C0) (join (verified V4.Data.wmap103C50) (verified V4.Data.wmap103C100))) (join (join (verified V4.Data.wmap103C150) (verified V4.Data.wmap103C200)) (join (verified V4.Data.wmap103C250) (verified V4.Data.wmap103C300)))) (join (join (join (verified V4.Data.wmap103C350) (verified V4.Data.wmap103C400)) (join (verified V4.Data.wmap103C450) (verified V4.Data.wmap103C500))) (join (join (verified V4.Data.wmap103C550) (verified V4.Data.wmap103C600)) (join (verified V4.Data.wmap103C650) (verified V4.Data.wmap103C675)))))⟩
