import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr9 "wr9"
#table V4.Data.wy9 "wy9" 10
#kernel_true V4.Data.wmap9P : (full wr9 761287 750907).ok
#kernel_true V4.Data.wmap9C0 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 0 50
#kernel_true V4.Data.wmap9C50 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 50 50
#kernel_true V4.Data.wmap9C100 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 100 50
#kernel_true V4.Data.wmap9C150 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 150 50
#kernel_true V4.Data.wmap9C200 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 200 50
#kernel_true V4.Data.wmap9C250 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 250 50
#kernel_true V4.Data.wmap9C300 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 300 50
#kernel_true V4.Data.wmap9C350 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 350 50
#kernel_true V4.Data.wmap9C400 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 400 50
#kernel_true V4.Data.wmap9C450 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 450 50
#kernel_true V4.Data.wmap9C500 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 500 50
#kernel_true V4.Data.wmap9C550 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 550 50
#kernel_true V4.Data.wmap9C600 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 600 50
#kernel_true V4.Data.wmap9C650 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 650 25
#kernel_true V4.Data.wmap9C675 : batch (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 675 18
theorem V4.Data.wmap9 : Checked (full wr9 761287 750907) (atN hf) (project 750907 wf wy9 9) 693 := ⟨V4.Data.wmap9P,(join (join (join (verified V4.Data.wmap9C0) (join (verified V4.Data.wmap9C50) (verified V4.Data.wmap9C100))) (join (join (verified V4.Data.wmap9C150) (verified V4.Data.wmap9C200)) (join (verified V4.Data.wmap9C250) (verified V4.Data.wmap9C300)))) (join (join (join (verified V4.Data.wmap9C350) (verified V4.Data.wmap9C400)) (join (verified V4.Data.wmap9C450) (verified V4.Data.wmap9C500))) (join (join (verified V4.Data.wmap9C550) (verified V4.Data.wmap9C600)) (join (verified V4.Data.wmap9C650) (verified V4.Data.wmap9C675)))))⟩
