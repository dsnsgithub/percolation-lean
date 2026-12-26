import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr44 "wr44"
#table V4.Data.wy44 "wy44" 10
#kernel_true V4.Data.wmap44P : (full wr44 761287 750907).ok
#kernel_true V4.Data.wmap44C0 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 0 50
#kernel_true V4.Data.wmap44C50 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 50 50
#kernel_true V4.Data.wmap44C100 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 100 50
#kernel_true V4.Data.wmap44C150 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 150 50
#kernel_true V4.Data.wmap44C200 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 200 50
#kernel_true V4.Data.wmap44C250 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 250 50
#kernel_true V4.Data.wmap44C300 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 300 50
#kernel_true V4.Data.wmap44C350 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 350 50
#kernel_true V4.Data.wmap44C400 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 400 50
#kernel_true V4.Data.wmap44C450 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 450 50
#kernel_true V4.Data.wmap44C500 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 500 50
#kernel_true V4.Data.wmap44C550 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 550 50
#kernel_true V4.Data.wmap44C600 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 600 50
#kernel_true V4.Data.wmap44C650 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 650 25
#kernel_true V4.Data.wmap44C675 : batch (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 675 18
theorem V4.Data.wmap44 : Checked (full wr44 761287 750907) (atN hf) (project 750907 wf wy44 44) 693 := ⟨V4.Data.wmap44P,(join (join (join (verified V4.Data.wmap44C0) (join (verified V4.Data.wmap44C50) (verified V4.Data.wmap44C100))) (join (join (verified V4.Data.wmap44C150) (verified V4.Data.wmap44C200)) (join (verified V4.Data.wmap44C250) (verified V4.Data.wmap44C300)))) (join (join (join (verified V4.Data.wmap44C350) (verified V4.Data.wmap44C400)) (join (verified V4.Data.wmap44C450) (verified V4.Data.wmap44C500))) (join (join (verified V4.Data.wmap44C550) (verified V4.Data.wmap44C600)) (join (verified V4.Data.wmap44C650) (verified V4.Data.wmap44C675)))))⟩
