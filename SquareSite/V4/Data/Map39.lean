import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr39 "wr39"
#table V4.Data.wy39 "wy39" 10
#kernel_true V4.Data.wmap39P : (full wr39 761287 750907).ok
#kernel_true V4.Data.wmap39C0 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 0 50
#kernel_true V4.Data.wmap39C50 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 50 50
#kernel_true V4.Data.wmap39C100 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 100 50
#kernel_true V4.Data.wmap39C150 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 150 50
#kernel_true V4.Data.wmap39C200 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 200 50
#kernel_true V4.Data.wmap39C250 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 250 50
#kernel_true V4.Data.wmap39C300 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 300 50
#kernel_true V4.Data.wmap39C350 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 350 50
#kernel_true V4.Data.wmap39C400 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 400 50
#kernel_true V4.Data.wmap39C450 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 450 50
#kernel_true V4.Data.wmap39C500 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 500 50
#kernel_true V4.Data.wmap39C550 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 550 50
#kernel_true V4.Data.wmap39C600 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 600 50
#kernel_true V4.Data.wmap39C650 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 650 25
#kernel_true V4.Data.wmap39C675 : batch (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 675 18
theorem V4.Data.wmap39 : Checked (full wr39 761287 750907) (atN hf) (project 750907 wf wy39 39) 693 := ⟨V4.Data.wmap39P,(join (join (join (verified V4.Data.wmap39C0) (join (verified V4.Data.wmap39C50) (verified V4.Data.wmap39C100))) (join (join (verified V4.Data.wmap39C150) (verified V4.Data.wmap39C200)) (join (verified V4.Data.wmap39C250) (verified V4.Data.wmap39C300)))) (join (join (join (verified V4.Data.wmap39C350) (verified V4.Data.wmap39C400)) (join (verified V4.Data.wmap39C450) (verified V4.Data.wmap39C500))) (join (join (verified V4.Data.wmap39C550) (verified V4.Data.wmap39C600)) (join (verified V4.Data.wmap39C650) (verified V4.Data.wmap39C675)))))⟩
