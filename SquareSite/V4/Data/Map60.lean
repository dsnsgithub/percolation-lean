import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr60 "wr60"
#table V4.Data.wy60 "wy60" 10
#kernel_true V4.Data.wmap60P : (full wr60 761287 750907).ok
#kernel_true V4.Data.wmap60C0 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 0 50
#kernel_true V4.Data.wmap60C50 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 50 50
#kernel_true V4.Data.wmap60C100 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 100 50
#kernel_true V4.Data.wmap60C150 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 150 50
#kernel_true V4.Data.wmap60C200 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 200 50
#kernel_true V4.Data.wmap60C250 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 250 50
#kernel_true V4.Data.wmap60C300 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 300 50
#kernel_true V4.Data.wmap60C350 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 350 50
#kernel_true V4.Data.wmap60C400 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 400 50
#kernel_true V4.Data.wmap60C450 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 450 50
#kernel_true V4.Data.wmap60C500 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 500 50
#kernel_true V4.Data.wmap60C550 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 550 50
#kernel_true V4.Data.wmap60C600 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 600 50
#kernel_true V4.Data.wmap60C650 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 650 25
#kernel_true V4.Data.wmap60C675 : batch (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 675 18
theorem V4.Data.wmap60 : Checked (full wr60 761287 750907) (atN hf) (project 750907 wf wy60 60) 693 := ⟨V4.Data.wmap60P,(join (join (join (verified V4.Data.wmap60C0) (join (verified V4.Data.wmap60C50) (verified V4.Data.wmap60C100))) (join (join (verified V4.Data.wmap60C150) (verified V4.Data.wmap60C200)) (join (verified V4.Data.wmap60C250) (verified V4.Data.wmap60C300)))) (join (join (join (verified V4.Data.wmap60C350) (verified V4.Data.wmap60C400)) (join (verified V4.Data.wmap60C450) (verified V4.Data.wmap60C500))) (join (join (verified V4.Data.wmap60C550) (verified V4.Data.wmap60C600)) (join (verified V4.Data.wmap60C650) (verified V4.Data.wmap60C675)))))⟩
