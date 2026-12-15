import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr95 "wr95"
#table V4.Data.wy95 "wy95" 10
#kernel_true V4.Data.wmap95P : (full wr95 761287 750907).ok
#kernel_true V4.Data.wmap95C0 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 0 50
#kernel_true V4.Data.wmap95C50 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 50 50
#kernel_true V4.Data.wmap95C100 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 100 50
#kernel_true V4.Data.wmap95C150 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 150 50
#kernel_true V4.Data.wmap95C200 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 200 50
#kernel_true V4.Data.wmap95C250 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 250 50
#kernel_true V4.Data.wmap95C300 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 300 50
#kernel_true V4.Data.wmap95C350 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 350 50
#kernel_true V4.Data.wmap95C400 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 400 50
#kernel_true V4.Data.wmap95C450 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 450 50
#kernel_true V4.Data.wmap95C500 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 500 50
#kernel_true V4.Data.wmap95C550 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 550 50
#kernel_true V4.Data.wmap95C600 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 600 50
#kernel_true V4.Data.wmap95C650 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 650 25
#kernel_true V4.Data.wmap95C675 : batch (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 675 18
theorem V4.Data.wmap95 : Checked (full wr95 761287 750907) (atN hf) (project 750907 wf wy95 95) 693 := ⟨V4.Data.wmap95P,(join (join (join (verified V4.Data.wmap95C0) (join (verified V4.Data.wmap95C50) (verified V4.Data.wmap95C100))) (join (join (verified V4.Data.wmap95C150) (verified V4.Data.wmap95C200)) (join (verified V4.Data.wmap95C250) (verified V4.Data.wmap95C300)))) (join (join (join (verified V4.Data.wmap95C350) (verified V4.Data.wmap95C400)) (join (verified V4.Data.wmap95C450) (verified V4.Data.wmap95C500))) (join (join (verified V4.Data.wmap95C550) (verified V4.Data.wmap95C600)) (join (verified V4.Data.wmap95C650) (verified V4.Data.wmap95C675)))))⟩
