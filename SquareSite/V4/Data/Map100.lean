import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr100 "wr100"
#table V4.Data.wy100 "wy100" 10
#kernel_true V4.Data.wmap100P : (full wr100 761287 750907).ok
#kernel_true V4.Data.wmap100C0 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 0 50
#kernel_true V4.Data.wmap100C50 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 50 50
#kernel_true V4.Data.wmap100C100 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 100 50
#kernel_true V4.Data.wmap100C150 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 150 50
#kernel_true V4.Data.wmap100C200 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 200 50
#kernel_true V4.Data.wmap100C250 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 250 50
#kernel_true V4.Data.wmap100C300 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 300 50
#kernel_true V4.Data.wmap100C350 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 350 50
#kernel_true V4.Data.wmap100C400 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 400 50
#kernel_true V4.Data.wmap100C450 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 450 50
#kernel_true V4.Data.wmap100C500 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 500 50
#kernel_true V4.Data.wmap100C550 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 550 50
#kernel_true V4.Data.wmap100C600 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 600 50
#kernel_true V4.Data.wmap100C650 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 650 25
#kernel_true V4.Data.wmap100C675 : batch (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 675 18
theorem V4.Data.wmap100 : Checked (full wr100 761287 750907) (atN hf) (project 750907 wf wy100 100) 693 := ⟨V4.Data.wmap100P,(join (join (join (verified V4.Data.wmap100C0) (join (verified V4.Data.wmap100C50) (verified V4.Data.wmap100C100))) (join (join (verified V4.Data.wmap100C150) (verified V4.Data.wmap100C200)) (join (verified V4.Data.wmap100C250) (verified V4.Data.wmap100C300)))) (join (join (join (verified V4.Data.wmap100C350) (verified V4.Data.wmap100C400)) (join (verified V4.Data.wmap100C450) (verified V4.Data.wmap100C500))) (join (join (verified V4.Data.wmap100C550) (verified V4.Data.wmap100C600)) (join (verified V4.Data.wmap100C650) (verified V4.Data.wmap100C675)))))⟩
