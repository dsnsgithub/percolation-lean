import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr13 "wr13"
#table V4.Data.wy13 "wy13" 10
#kernel_true V4.Data.wmap13P : (full wr13 761287 750907).ok
#kernel_true V4.Data.wmap13C0 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 0 50
#kernel_true V4.Data.wmap13C50 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 50 50
#kernel_true V4.Data.wmap13C100 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 100 50
#kernel_true V4.Data.wmap13C150 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 150 50
#kernel_true V4.Data.wmap13C200 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 200 50
#kernel_true V4.Data.wmap13C250 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 250 50
#kernel_true V4.Data.wmap13C300 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 300 50
#kernel_true V4.Data.wmap13C350 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 350 50
#kernel_true V4.Data.wmap13C400 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 400 50
#kernel_true V4.Data.wmap13C450 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 450 50
#kernel_true V4.Data.wmap13C500 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 500 50
#kernel_true V4.Data.wmap13C550 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 550 50
#kernel_true V4.Data.wmap13C600 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 600 50
#kernel_true V4.Data.wmap13C650 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 650 25
#kernel_true V4.Data.wmap13C675 : batch (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 675 18
theorem V4.Data.wmap13 : Checked (full wr13 761287 750907) (atN hf) (project 750907 wf wy13 13) 693 := ⟨V4.Data.wmap13P,(join (join (join (verified V4.Data.wmap13C0) (join (verified V4.Data.wmap13C50) (verified V4.Data.wmap13C100))) (join (join (verified V4.Data.wmap13C150) (verified V4.Data.wmap13C200)) (join (verified V4.Data.wmap13C250) (verified V4.Data.wmap13C300)))) (join (join (join (verified V4.Data.wmap13C350) (verified V4.Data.wmap13C400)) (join (verified V4.Data.wmap13C450) (verified V4.Data.wmap13C500))) (join (join (verified V4.Data.wmap13C550) (verified V4.Data.wmap13C600)) (join (verified V4.Data.wmap13C650) (verified V4.Data.wmap13C675)))))⟩
