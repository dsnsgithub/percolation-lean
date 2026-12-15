import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr34 "wr34"
#table V4.Data.wy34 "wy34" 10
#kernel_true V4.Data.wmap34P : (full wr34 761287 750907).ok
#kernel_true V4.Data.wmap34C0 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 0 50
#kernel_true V4.Data.wmap34C50 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 50 50
#kernel_true V4.Data.wmap34C100 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 100 50
#kernel_true V4.Data.wmap34C150 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 150 50
#kernel_true V4.Data.wmap34C200 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 200 50
#kernel_true V4.Data.wmap34C250 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 250 50
#kernel_true V4.Data.wmap34C300 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 300 50
#kernel_true V4.Data.wmap34C350 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 350 50
#kernel_true V4.Data.wmap34C400 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 400 50
#kernel_true V4.Data.wmap34C450 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 450 50
#kernel_true V4.Data.wmap34C500 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 500 50
#kernel_true V4.Data.wmap34C550 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 550 50
#kernel_true V4.Data.wmap34C600 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 600 50
#kernel_true V4.Data.wmap34C650 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 650 25
#kernel_true V4.Data.wmap34C675 : batch (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 675 18
theorem V4.Data.wmap34 : Checked (full wr34 761287 750907) (atN hf) (project 750907 wf wy34 34) 693 := ⟨V4.Data.wmap34P,(join (join (join (verified V4.Data.wmap34C0) (join (verified V4.Data.wmap34C50) (verified V4.Data.wmap34C100))) (join (join (verified V4.Data.wmap34C150) (verified V4.Data.wmap34C200)) (join (verified V4.Data.wmap34C250) (verified V4.Data.wmap34C300)))) (join (join (join (verified V4.Data.wmap34C350) (verified V4.Data.wmap34C400)) (join (verified V4.Data.wmap34C450) (verified V4.Data.wmap34C500))) (join (join (verified V4.Data.wmap34C550) (verified V4.Data.wmap34C600)) (join (verified V4.Data.wmap34C650) (verified V4.Data.wmap34C675)))))⟩
