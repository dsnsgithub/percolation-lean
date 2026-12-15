import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr70 "wr70"
#table V4.Data.wy70 "wy70" 10
#kernel_true V4.Data.wmap70P : (full wr70 761287 750907).ok
#kernel_true V4.Data.wmap70C0 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 0 50
#kernel_true V4.Data.wmap70C50 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 50 50
#kernel_true V4.Data.wmap70C100 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 100 50
#kernel_true V4.Data.wmap70C150 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 150 50
#kernel_true V4.Data.wmap70C200 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 200 50
#kernel_true V4.Data.wmap70C250 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 250 50
#kernel_true V4.Data.wmap70C300 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 300 50
#kernel_true V4.Data.wmap70C350 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 350 50
#kernel_true V4.Data.wmap70C400 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 400 50
#kernel_true V4.Data.wmap70C450 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 450 50
#kernel_true V4.Data.wmap70C500 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 500 50
#kernel_true V4.Data.wmap70C550 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 550 50
#kernel_true V4.Data.wmap70C600 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 600 50
#kernel_true V4.Data.wmap70C650 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 650 25
#kernel_true V4.Data.wmap70C675 : batch (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 675 18
theorem V4.Data.wmap70 : Checked (full wr70 761287 750907) (atN hf) (project 750907 wf wy70 70) 693 := ⟨V4.Data.wmap70P,(join (join (join (verified V4.Data.wmap70C0) (join (verified V4.Data.wmap70C50) (verified V4.Data.wmap70C100))) (join (join (verified V4.Data.wmap70C150) (verified V4.Data.wmap70C200)) (join (verified V4.Data.wmap70C250) (verified V4.Data.wmap70C300)))) (join (join (join (verified V4.Data.wmap70C350) (verified V4.Data.wmap70C400)) (join (verified V4.Data.wmap70C450) (verified V4.Data.wmap70C500))) (join (join (verified V4.Data.wmap70C550) (verified V4.Data.wmap70C600)) (join (verified V4.Data.wmap70C650) (verified V4.Data.wmap70C675)))))⟩
