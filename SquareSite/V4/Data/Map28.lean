import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr28 "wr28"
#table V4.Data.wy28 "wy28" 10
#kernel_true V4.Data.wmap28P : (full wr28 761287 750907).ok
#kernel_true V4.Data.wmap28C0 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 0 50
#kernel_true V4.Data.wmap28C50 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 50 50
#kernel_true V4.Data.wmap28C100 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 100 50
#kernel_true V4.Data.wmap28C150 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 150 50
#kernel_true V4.Data.wmap28C200 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 200 50
#kernel_true V4.Data.wmap28C250 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 250 50
#kernel_true V4.Data.wmap28C300 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 300 50
#kernel_true V4.Data.wmap28C350 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 350 50
#kernel_true V4.Data.wmap28C400 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 400 50
#kernel_true V4.Data.wmap28C450 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 450 50
#kernel_true V4.Data.wmap28C500 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 500 50
#kernel_true V4.Data.wmap28C550 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 550 50
#kernel_true V4.Data.wmap28C600 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 600 50
#kernel_true V4.Data.wmap28C650 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 650 25
#kernel_true V4.Data.wmap28C675 : batch (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 675 18
theorem V4.Data.wmap28 : Checked (full wr28 761287 750907) (atN hf) (project 750907 wf wy28 28) 693 := ⟨V4.Data.wmap28P,(join (join (join (verified V4.Data.wmap28C0) (join (verified V4.Data.wmap28C50) (verified V4.Data.wmap28C100))) (join (join (verified V4.Data.wmap28C150) (verified V4.Data.wmap28C200)) (join (verified V4.Data.wmap28C250) (verified V4.Data.wmap28C300)))) (join (join (join (verified V4.Data.wmap28C350) (verified V4.Data.wmap28C400)) (join (verified V4.Data.wmap28C450) (verified V4.Data.wmap28C500))) (join (join (verified V4.Data.wmap28C550) (verified V4.Data.wmap28C600)) (join (verified V4.Data.wmap28C650) (verified V4.Data.wmap28C675)))))⟩
