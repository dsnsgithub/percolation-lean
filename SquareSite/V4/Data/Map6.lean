import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr6 "wr6"
#table V4.Data.wy6 "wy6" 10
#kernel_true V4.Data.wmap6P : (full wr6 761287 750907).ok
#kernel_true V4.Data.wmap6C0 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 0 50
#kernel_true V4.Data.wmap6C50 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 50 50
#kernel_true V4.Data.wmap6C100 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 100 50
#kernel_true V4.Data.wmap6C150 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 150 50
#kernel_true V4.Data.wmap6C200 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 200 50
#kernel_true V4.Data.wmap6C250 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 250 50
#kernel_true V4.Data.wmap6C300 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 300 50
#kernel_true V4.Data.wmap6C350 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 350 50
#kernel_true V4.Data.wmap6C400 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 400 50
#kernel_true V4.Data.wmap6C450 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 450 50
#kernel_true V4.Data.wmap6C500 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 500 50
#kernel_true V4.Data.wmap6C550 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 550 50
#kernel_true V4.Data.wmap6C600 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 600 50
#kernel_true V4.Data.wmap6C650 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 650 25
#kernel_true V4.Data.wmap6C675 : batch (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 675 18
theorem V4.Data.wmap6 : Checked (full wr6 761287 750907) (atN hf) (project 750907 wf wy6 6) 693 := ⟨V4.Data.wmap6P,(join (join (join (verified V4.Data.wmap6C0) (join (verified V4.Data.wmap6C50) (verified V4.Data.wmap6C100))) (join (join (verified V4.Data.wmap6C150) (verified V4.Data.wmap6C200)) (join (verified V4.Data.wmap6C250) (verified V4.Data.wmap6C300)))) (join (join (join (verified V4.Data.wmap6C350) (verified V4.Data.wmap6C400)) (join (verified V4.Data.wmap6C450) (verified V4.Data.wmap6C500))) (join (join (verified V4.Data.wmap6C550) (verified V4.Data.wmap6C600)) (join (verified V4.Data.wmap6C650) (verified V4.Data.wmap6C675)))))⟩
