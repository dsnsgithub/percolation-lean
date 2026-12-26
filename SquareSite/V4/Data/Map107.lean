import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr107 "wr107"
#table V4.Data.wy107 "wy107" 10
#kernel_true V4.Data.wmap107P : (full wr107 761287 750907).ok
#kernel_true V4.Data.wmap107C0 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 0 50
#kernel_true V4.Data.wmap107C50 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 50 50
#kernel_true V4.Data.wmap107C100 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 100 50
#kernel_true V4.Data.wmap107C150 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 150 50
#kernel_true V4.Data.wmap107C200 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 200 50
#kernel_true V4.Data.wmap107C250 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 250 50
#kernel_true V4.Data.wmap107C300 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 300 50
#kernel_true V4.Data.wmap107C350 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 350 50
#kernel_true V4.Data.wmap107C400 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 400 50
#kernel_true V4.Data.wmap107C450 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 450 50
#kernel_true V4.Data.wmap107C500 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 500 50
#kernel_true V4.Data.wmap107C550 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 550 50
#kernel_true V4.Data.wmap107C600 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 600 50
#kernel_true V4.Data.wmap107C650 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 650 25
#kernel_true V4.Data.wmap107C675 : batch (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 675 18
theorem V4.Data.wmap107 : Checked (full wr107 761287 750907) (atN hf) (project 750907 wf wy107 107) 693 := ⟨V4.Data.wmap107P,(join (join (join (verified V4.Data.wmap107C0) (join (verified V4.Data.wmap107C50) (verified V4.Data.wmap107C100))) (join (join (verified V4.Data.wmap107C150) (verified V4.Data.wmap107C200)) (join (verified V4.Data.wmap107C250) (verified V4.Data.wmap107C300)))) (join (join (join (verified V4.Data.wmap107C350) (verified V4.Data.wmap107C400)) (join (verified V4.Data.wmap107C450) (verified V4.Data.wmap107C500))) (join (join (verified V4.Data.wmap107C550) (verified V4.Data.wmap107C600)) (join (verified V4.Data.wmap107C650) (verified V4.Data.wmap107C675)))))⟩
