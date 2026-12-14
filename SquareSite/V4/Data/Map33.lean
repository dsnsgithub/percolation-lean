import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr33 "wr33"
#table V4.Data.wy33 "wy33" 10
#kernel_true V4.Data.wmap33P : (full wr33 761287 750907).ok
#kernel_true V4.Data.wmap33C0 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 0 50
#kernel_true V4.Data.wmap33C50 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 50 50
#kernel_true V4.Data.wmap33C100 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 100 50
#kernel_true V4.Data.wmap33C150 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 150 50
#kernel_true V4.Data.wmap33C200 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 200 50
#kernel_true V4.Data.wmap33C250 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 250 50
#kernel_true V4.Data.wmap33C300 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 300 50
#kernel_true V4.Data.wmap33C350 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 350 50
#kernel_true V4.Data.wmap33C400 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 400 50
#kernel_true V4.Data.wmap33C450 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 450 50
#kernel_true V4.Data.wmap33C500 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 500 50
#kernel_true V4.Data.wmap33C550 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 550 50
#kernel_true V4.Data.wmap33C600 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 600 50
#kernel_true V4.Data.wmap33C650 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 650 25
#kernel_true V4.Data.wmap33C675 : batch (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 675 18
theorem V4.Data.wmap33 : Checked (full wr33 761287 750907) (atN hf) (project 750907 wf wy33 33) 693 := ⟨V4.Data.wmap33P,(join (join (join (verified V4.Data.wmap33C0) (join (verified V4.Data.wmap33C50) (verified V4.Data.wmap33C100))) (join (join (verified V4.Data.wmap33C150) (verified V4.Data.wmap33C200)) (join (verified V4.Data.wmap33C250) (verified V4.Data.wmap33C300)))) (join (join (join (verified V4.Data.wmap33C350) (verified V4.Data.wmap33C400)) (join (verified V4.Data.wmap33C450) (verified V4.Data.wmap33C500))) (join (join (verified V4.Data.wmap33C550) (verified V4.Data.wmap33C600)) (join (verified V4.Data.wmap33C650) (verified V4.Data.wmap33C675)))))⟩
