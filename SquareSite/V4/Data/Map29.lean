import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr29 "wr29"
#table V4.Data.wy29 "wy29" 10
#kernel_true V4.Data.wmap29P : (full wr29 761287 750907).ok
#kernel_true V4.Data.wmap29C0 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 0 50
#kernel_true V4.Data.wmap29C50 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 50 50
#kernel_true V4.Data.wmap29C100 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 100 50
#kernel_true V4.Data.wmap29C150 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 150 50
#kernel_true V4.Data.wmap29C200 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 200 50
#kernel_true V4.Data.wmap29C250 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 250 50
#kernel_true V4.Data.wmap29C300 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 300 50
#kernel_true V4.Data.wmap29C350 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 350 50
#kernel_true V4.Data.wmap29C400 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 400 50
#kernel_true V4.Data.wmap29C450 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 450 50
#kernel_true V4.Data.wmap29C500 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 500 50
#kernel_true V4.Data.wmap29C550 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 550 50
#kernel_true V4.Data.wmap29C600 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 600 50
#kernel_true V4.Data.wmap29C650 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 650 25
#kernel_true V4.Data.wmap29C675 : batch (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 675 18
theorem V4.Data.wmap29 : Checked (full wr29 761287 750907) (atN hf) (project 750907 wf wy29 29) 693 := ⟨V4.Data.wmap29P,(join (join (join (verified V4.Data.wmap29C0) (join (verified V4.Data.wmap29C50) (verified V4.Data.wmap29C100))) (join (join (verified V4.Data.wmap29C150) (verified V4.Data.wmap29C200)) (join (verified V4.Data.wmap29C250) (verified V4.Data.wmap29C300)))) (join (join (join (verified V4.Data.wmap29C350) (verified V4.Data.wmap29C400)) (join (verified V4.Data.wmap29C450) (verified V4.Data.wmap29C500))) (join (join (verified V4.Data.wmap29C550) (verified V4.Data.wmap29C600)) (join (verified V4.Data.wmap29C650) (verified V4.Data.wmap29C675)))))⟩
