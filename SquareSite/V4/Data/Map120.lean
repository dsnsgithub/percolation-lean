import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr120 "wr120"
#table V4.Data.wy120 "wy120" 10
#kernel_true V4.Data.wmap120P : (full wr120 761287 750907).ok
#kernel_true V4.Data.wmap120C0 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 0 50
#kernel_true V4.Data.wmap120C50 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 50 50
#kernel_true V4.Data.wmap120C100 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 100 50
#kernel_true V4.Data.wmap120C150 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 150 50
#kernel_true V4.Data.wmap120C200 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 200 50
#kernel_true V4.Data.wmap120C250 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 250 50
#kernel_true V4.Data.wmap120C300 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 300 50
#kernel_true V4.Data.wmap120C350 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 350 50
#kernel_true V4.Data.wmap120C400 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 400 50
#kernel_true V4.Data.wmap120C450 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 450 50
#kernel_true V4.Data.wmap120C500 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 500 50
#kernel_true V4.Data.wmap120C550 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 550 50
#kernel_true V4.Data.wmap120C600 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 600 50
#kernel_true V4.Data.wmap120C650 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 650 25
#kernel_true V4.Data.wmap120C675 : batch (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 675 18
theorem V4.Data.wmap120 : Checked (full wr120 761287 750907) (atN hf) (project 750907 wf wy120 120) 693 := ⟨V4.Data.wmap120P,(join (join (join (verified V4.Data.wmap120C0) (join (verified V4.Data.wmap120C50) (verified V4.Data.wmap120C100))) (join (join (verified V4.Data.wmap120C150) (verified V4.Data.wmap120C200)) (join (verified V4.Data.wmap120C250) (verified V4.Data.wmap120C300)))) (join (join (join (verified V4.Data.wmap120C350) (verified V4.Data.wmap120C400)) (join (verified V4.Data.wmap120C450) (verified V4.Data.wmap120C500))) (join (join (verified V4.Data.wmap120C550) (verified V4.Data.wmap120C600)) (join (verified V4.Data.wmap120C650) (verified V4.Data.wmap120C675)))))⟩
