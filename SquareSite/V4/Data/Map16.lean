import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr16 "wr16"
#table V4.Data.wy16 "wy16" 10
#kernel_true V4.Data.wmap16P : (full wr16 761287 750907).ok
#kernel_true V4.Data.wmap16C0 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 0 50
#kernel_true V4.Data.wmap16C50 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 50 50
#kernel_true V4.Data.wmap16C100 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 100 50
#kernel_true V4.Data.wmap16C150 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 150 50
#kernel_true V4.Data.wmap16C200 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 200 50
#kernel_true V4.Data.wmap16C250 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 250 50
#kernel_true V4.Data.wmap16C300 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 300 50
#kernel_true V4.Data.wmap16C350 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 350 50
#kernel_true V4.Data.wmap16C400 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 400 50
#kernel_true V4.Data.wmap16C450 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 450 50
#kernel_true V4.Data.wmap16C500 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 500 50
#kernel_true V4.Data.wmap16C550 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 550 50
#kernel_true V4.Data.wmap16C600 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 600 50
#kernel_true V4.Data.wmap16C650 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 650 25
#kernel_true V4.Data.wmap16C675 : batch (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 675 18
theorem V4.Data.wmap16 : Checked (full wr16 761287 750907) (atN hf) (project 750907 wf wy16 16) 693 := ⟨V4.Data.wmap16P,(join (join (join (verified V4.Data.wmap16C0) (join (verified V4.Data.wmap16C50) (verified V4.Data.wmap16C100))) (join (join (verified V4.Data.wmap16C150) (verified V4.Data.wmap16C200)) (join (verified V4.Data.wmap16C250) (verified V4.Data.wmap16C300)))) (join (join (join (verified V4.Data.wmap16C350) (verified V4.Data.wmap16C400)) (join (verified V4.Data.wmap16C450) (verified V4.Data.wmap16C500))) (join (join (verified V4.Data.wmap16C550) (verified V4.Data.wmap16C600)) (join (verified V4.Data.wmap16C650) (verified V4.Data.wmap16C675)))))⟩
