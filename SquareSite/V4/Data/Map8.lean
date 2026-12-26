import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr8 "wr8"
#table V4.Data.wy8 "wy8" 10
#kernel_true V4.Data.wmap8P : (full wr8 761287 750907).ok
#kernel_true V4.Data.wmap8C0 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 0 50
#kernel_true V4.Data.wmap8C50 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 50 50
#kernel_true V4.Data.wmap8C100 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 100 50
#kernel_true V4.Data.wmap8C150 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 150 50
#kernel_true V4.Data.wmap8C200 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 200 50
#kernel_true V4.Data.wmap8C250 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 250 50
#kernel_true V4.Data.wmap8C300 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 300 50
#kernel_true V4.Data.wmap8C350 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 350 50
#kernel_true V4.Data.wmap8C400 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 400 50
#kernel_true V4.Data.wmap8C450 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 450 50
#kernel_true V4.Data.wmap8C500 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 500 50
#kernel_true V4.Data.wmap8C550 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 550 50
#kernel_true V4.Data.wmap8C600 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 600 50
#kernel_true V4.Data.wmap8C650 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 650 25
#kernel_true V4.Data.wmap8C675 : batch (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 675 18
theorem V4.Data.wmap8 : Checked (full wr8 761287 750907) (atN hf) (project 750907 wf wy8 8) 693 := ⟨V4.Data.wmap8P,(join (join (join (verified V4.Data.wmap8C0) (join (verified V4.Data.wmap8C50) (verified V4.Data.wmap8C100))) (join (join (verified V4.Data.wmap8C150) (verified V4.Data.wmap8C200)) (join (verified V4.Data.wmap8C250) (verified V4.Data.wmap8C300)))) (join (join (join (verified V4.Data.wmap8C350) (verified V4.Data.wmap8C400)) (join (verified V4.Data.wmap8C450) (verified V4.Data.wmap8C500))) (join (join (verified V4.Data.wmap8C550) (verified V4.Data.wmap8C600)) (join (verified V4.Data.wmap8C650) (verified V4.Data.wmap8C675)))))⟩
