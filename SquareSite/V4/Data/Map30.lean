import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr30 "wr30"
#table V4.Data.wy30 "wy30" 10
#kernel_true V4.Data.wmap30P : (full wr30 761287 750907).ok
#kernel_true V4.Data.wmap30C0 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 0 50
#kernel_true V4.Data.wmap30C50 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 50 50
#kernel_true V4.Data.wmap30C100 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 100 50
#kernel_true V4.Data.wmap30C150 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 150 50
#kernel_true V4.Data.wmap30C200 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 200 50
#kernel_true V4.Data.wmap30C250 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 250 50
#kernel_true V4.Data.wmap30C300 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 300 50
#kernel_true V4.Data.wmap30C350 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 350 50
#kernel_true V4.Data.wmap30C400 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 400 50
#kernel_true V4.Data.wmap30C450 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 450 50
#kernel_true V4.Data.wmap30C500 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 500 50
#kernel_true V4.Data.wmap30C550 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 550 50
#kernel_true V4.Data.wmap30C600 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 600 50
#kernel_true V4.Data.wmap30C650 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 650 25
#kernel_true V4.Data.wmap30C675 : batch (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 675 18
theorem V4.Data.wmap30 : Checked (full wr30 761287 750907) (atN hf) (project 750907 wf wy30 30) 693 := ⟨V4.Data.wmap30P,(join (join (join (verified V4.Data.wmap30C0) (join (verified V4.Data.wmap30C50) (verified V4.Data.wmap30C100))) (join (join (verified V4.Data.wmap30C150) (verified V4.Data.wmap30C200)) (join (verified V4.Data.wmap30C250) (verified V4.Data.wmap30C300)))) (join (join (join (verified V4.Data.wmap30C350) (verified V4.Data.wmap30C400)) (join (verified V4.Data.wmap30C450) (verified V4.Data.wmap30C500))) (join (join (verified V4.Data.wmap30C550) (verified V4.Data.wmap30C600)) (join (verified V4.Data.wmap30C650) (verified V4.Data.wmap30C675)))))⟩
