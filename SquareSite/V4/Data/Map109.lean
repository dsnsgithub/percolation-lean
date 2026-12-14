import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr109 "wr109"
#table V4.Data.wy109 "wy109" 10
#kernel_true V4.Data.wmap109P : (full wr109 761287 750907).ok
#kernel_true V4.Data.wmap109C0 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 0 50
#kernel_true V4.Data.wmap109C50 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 50 50
#kernel_true V4.Data.wmap109C100 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 100 50
#kernel_true V4.Data.wmap109C150 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 150 50
#kernel_true V4.Data.wmap109C200 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 200 50
#kernel_true V4.Data.wmap109C250 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 250 50
#kernel_true V4.Data.wmap109C300 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 300 50
#kernel_true V4.Data.wmap109C350 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 350 50
#kernel_true V4.Data.wmap109C400 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 400 50
#kernel_true V4.Data.wmap109C450 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 450 50
#kernel_true V4.Data.wmap109C500 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 500 50
#kernel_true V4.Data.wmap109C550 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 550 50
#kernel_true V4.Data.wmap109C600 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 600 50
#kernel_true V4.Data.wmap109C650 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 650 25
#kernel_true V4.Data.wmap109C675 : batch (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 675 18
theorem V4.Data.wmap109 : Checked (full wr109 761287 750907) (atN hf) (project 750907 wf wy109 109) 693 := ⟨V4.Data.wmap109P,(join (join (join (verified V4.Data.wmap109C0) (join (verified V4.Data.wmap109C50) (verified V4.Data.wmap109C100))) (join (join (verified V4.Data.wmap109C150) (verified V4.Data.wmap109C200)) (join (verified V4.Data.wmap109C250) (verified V4.Data.wmap109C300)))) (join (join (join (verified V4.Data.wmap109C350) (verified V4.Data.wmap109C400)) (join (verified V4.Data.wmap109C450) (verified V4.Data.wmap109C500))) (join (join (verified V4.Data.wmap109C550) (verified V4.Data.wmap109C600)) (join (verified V4.Data.wmap109C650) (verified V4.Data.wmap109C675)))))⟩
