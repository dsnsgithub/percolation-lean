import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr41 "wr41"
#table V4.Data.wy41 "wy41" 10
#kernel_true V4.Data.wmap41P : (full wr41 761287 750907).ok
#kernel_true V4.Data.wmap41C0 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 0 50
#kernel_true V4.Data.wmap41C50 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 50 50
#kernel_true V4.Data.wmap41C100 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 100 50
#kernel_true V4.Data.wmap41C150 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 150 50
#kernel_true V4.Data.wmap41C200 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 200 50
#kernel_true V4.Data.wmap41C250 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 250 50
#kernel_true V4.Data.wmap41C300 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 300 50
#kernel_true V4.Data.wmap41C350 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 350 50
#kernel_true V4.Data.wmap41C400 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 400 50
#kernel_true V4.Data.wmap41C450 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 450 50
#kernel_true V4.Data.wmap41C500 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 500 50
#kernel_true V4.Data.wmap41C550 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 550 50
#kernel_true V4.Data.wmap41C600 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 600 50
#kernel_true V4.Data.wmap41C650 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 650 25
#kernel_true V4.Data.wmap41C675 : batch (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 675 18
theorem V4.Data.wmap41 : Checked (full wr41 761287 750907) (atN hf) (project 750907 wf wy41 41) 693 := ⟨V4.Data.wmap41P,(join (join (join (verified V4.Data.wmap41C0) (join (verified V4.Data.wmap41C50) (verified V4.Data.wmap41C100))) (join (join (verified V4.Data.wmap41C150) (verified V4.Data.wmap41C200)) (join (verified V4.Data.wmap41C250) (verified V4.Data.wmap41C300)))) (join (join (join (verified V4.Data.wmap41C350) (verified V4.Data.wmap41C400)) (join (verified V4.Data.wmap41C450) (verified V4.Data.wmap41C500))) (join (join (verified V4.Data.wmap41C550) (verified V4.Data.wmap41C600)) (join (verified V4.Data.wmap41C650) (verified V4.Data.wmap41C675)))))⟩
