import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr106 "wr106"
#table V4.Data.wy106 "wy106" 10
#kernel_true V4.Data.wmap106P : (full wr106 761287 750907).ok
#kernel_true V4.Data.wmap106C0 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 0 50
#kernel_true V4.Data.wmap106C50 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 50 50
#kernel_true V4.Data.wmap106C100 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 100 50
#kernel_true V4.Data.wmap106C150 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 150 50
#kernel_true V4.Data.wmap106C200 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 200 50
#kernel_true V4.Data.wmap106C250 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 250 50
#kernel_true V4.Data.wmap106C300 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 300 50
#kernel_true V4.Data.wmap106C350 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 350 50
#kernel_true V4.Data.wmap106C400 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 400 50
#kernel_true V4.Data.wmap106C450 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 450 50
#kernel_true V4.Data.wmap106C500 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 500 50
#kernel_true V4.Data.wmap106C550 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 550 50
#kernel_true V4.Data.wmap106C600 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 600 50
#kernel_true V4.Data.wmap106C650 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 650 25
#kernel_true V4.Data.wmap106C675 : batch (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 675 18
theorem V4.Data.wmap106 : Checked (full wr106 761287 750907) (atN hf) (project 750907 wf wy106 106) 693 := ⟨V4.Data.wmap106P,(join (join (join (verified V4.Data.wmap106C0) (join (verified V4.Data.wmap106C50) (verified V4.Data.wmap106C100))) (join (join (verified V4.Data.wmap106C150) (verified V4.Data.wmap106C200)) (join (verified V4.Data.wmap106C250) (verified V4.Data.wmap106C300)))) (join (join (join (verified V4.Data.wmap106C350) (verified V4.Data.wmap106C400)) (join (verified V4.Data.wmap106C450) (verified V4.Data.wmap106C500))) (join (join (verified V4.Data.wmap106C550) (verified V4.Data.wmap106C600)) (join (verified V4.Data.wmap106C650) (verified V4.Data.wmap106C675)))))⟩
