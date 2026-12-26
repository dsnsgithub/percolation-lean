import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr69 "wr69"
#table V4.Data.wy69 "wy69" 10
#kernel_true V4.Data.wmap69P : (full wr69 761287 750907).ok
#kernel_true V4.Data.wmap69C0 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 0 50
#kernel_true V4.Data.wmap69C50 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 50 50
#kernel_true V4.Data.wmap69C100 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 100 50
#kernel_true V4.Data.wmap69C150 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 150 50
#kernel_true V4.Data.wmap69C200 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 200 50
#kernel_true V4.Data.wmap69C250 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 250 50
#kernel_true V4.Data.wmap69C300 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 300 50
#kernel_true V4.Data.wmap69C350 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 350 50
#kernel_true V4.Data.wmap69C400 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 400 50
#kernel_true V4.Data.wmap69C450 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 450 50
#kernel_true V4.Data.wmap69C500 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 500 50
#kernel_true V4.Data.wmap69C550 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 550 50
#kernel_true V4.Data.wmap69C600 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 600 50
#kernel_true V4.Data.wmap69C650 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 650 25
#kernel_true V4.Data.wmap69C675 : batch (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 675 18
theorem V4.Data.wmap69 : Checked (full wr69 761287 750907) (atN hf) (project 750907 wf wy69 69) 693 := ⟨V4.Data.wmap69P,(join (join (join (verified V4.Data.wmap69C0) (join (verified V4.Data.wmap69C50) (verified V4.Data.wmap69C100))) (join (join (verified V4.Data.wmap69C150) (verified V4.Data.wmap69C200)) (join (verified V4.Data.wmap69C250) (verified V4.Data.wmap69C300)))) (join (join (join (verified V4.Data.wmap69C350) (verified V4.Data.wmap69C400)) (join (verified V4.Data.wmap69C450) (verified V4.Data.wmap69C500))) (join (join (verified V4.Data.wmap69C550) (verified V4.Data.wmap69C600)) (join (verified V4.Data.wmap69C650) (verified V4.Data.wmap69C675)))))⟩
