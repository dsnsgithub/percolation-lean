import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr79 "wr79"
#table V4.Data.wy79 "wy79" 10
#kernel_true V4.Data.wmap79P : (full wr79 761287 750907).ok
#kernel_true V4.Data.wmap79C0 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 0 50
#kernel_true V4.Data.wmap79C50 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 50 50
#kernel_true V4.Data.wmap79C100 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 100 50
#kernel_true V4.Data.wmap79C150 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 150 50
#kernel_true V4.Data.wmap79C200 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 200 50
#kernel_true V4.Data.wmap79C250 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 250 50
#kernel_true V4.Data.wmap79C300 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 300 50
#kernel_true V4.Data.wmap79C350 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 350 50
#kernel_true V4.Data.wmap79C400 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 400 50
#kernel_true V4.Data.wmap79C450 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 450 50
#kernel_true V4.Data.wmap79C500 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 500 50
#kernel_true V4.Data.wmap79C550 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 550 50
#kernel_true V4.Data.wmap79C600 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 600 50
#kernel_true V4.Data.wmap79C650 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 650 25
#kernel_true V4.Data.wmap79C675 : batch (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 675 18
theorem V4.Data.wmap79 : Checked (full wr79 761287 750907) (atN hf) (project 750907 wf wy79 79) 693 := ⟨V4.Data.wmap79P,(join (join (join (verified V4.Data.wmap79C0) (join (verified V4.Data.wmap79C50) (verified V4.Data.wmap79C100))) (join (join (verified V4.Data.wmap79C150) (verified V4.Data.wmap79C200)) (join (verified V4.Data.wmap79C250) (verified V4.Data.wmap79C300)))) (join (join (join (verified V4.Data.wmap79C350) (verified V4.Data.wmap79C400)) (join (verified V4.Data.wmap79C450) (verified V4.Data.wmap79C500))) (join (join (verified V4.Data.wmap79C550) (verified V4.Data.wmap79C600)) (join (verified V4.Data.wmap79C650) (verified V4.Data.wmap79C675)))))⟩
