import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr115 "wr115"
#table V4.Data.wy115 "wy115" 10
#kernel_true V4.Data.wmap115P : (full wr115 761287 750907).ok
#kernel_true V4.Data.wmap115C0 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 0 50
#kernel_true V4.Data.wmap115C50 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 50 50
#kernel_true V4.Data.wmap115C100 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 100 50
#kernel_true V4.Data.wmap115C150 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 150 50
#kernel_true V4.Data.wmap115C200 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 200 50
#kernel_true V4.Data.wmap115C250 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 250 50
#kernel_true V4.Data.wmap115C300 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 300 50
#kernel_true V4.Data.wmap115C350 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 350 50
#kernel_true V4.Data.wmap115C400 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 400 50
#kernel_true V4.Data.wmap115C450 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 450 50
#kernel_true V4.Data.wmap115C500 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 500 50
#kernel_true V4.Data.wmap115C550 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 550 50
#kernel_true V4.Data.wmap115C600 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 600 50
#kernel_true V4.Data.wmap115C650 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 650 25
#kernel_true V4.Data.wmap115C675 : batch (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 675 18
theorem V4.Data.wmap115 : Checked (full wr115 761287 750907) (atN hf) (project 750907 wf wy115 115) 693 := ⟨V4.Data.wmap115P,(join (join (join (verified V4.Data.wmap115C0) (join (verified V4.Data.wmap115C50) (verified V4.Data.wmap115C100))) (join (join (verified V4.Data.wmap115C150) (verified V4.Data.wmap115C200)) (join (verified V4.Data.wmap115C250) (verified V4.Data.wmap115C300)))) (join (join (join (verified V4.Data.wmap115C350) (verified V4.Data.wmap115C400)) (join (verified V4.Data.wmap115C450) (verified V4.Data.wmap115C500))) (join (join (verified V4.Data.wmap115C550) (verified V4.Data.wmap115C600)) (join (verified V4.Data.wmap115C650) (verified V4.Data.wmap115C675)))))⟩
