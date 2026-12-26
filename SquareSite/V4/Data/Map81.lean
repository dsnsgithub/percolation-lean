import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr81 "wr81"
#table V4.Data.wy81 "wy81" 10
#kernel_true V4.Data.wmap81P : (full wr81 761287 750907).ok
#kernel_true V4.Data.wmap81C0 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 0 50
#kernel_true V4.Data.wmap81C50 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 50 50
#kernel_true V4.Data.wmap81C100 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 100 50
#kernel_true V4.Data.wmap81C150 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 150 50
#kernel_true V4.Data.wmap81C200 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 200 50
#kernel_true V4.Data.wmap81C250 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 250 50
#kernel_true V4.Data.wmap81C300 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 300 50
#kernel_true V4.Data.wmap81C350 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 350 50
#kernel_true V4.Data.wmap81C400 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 400 50
#kernel_true V4.Data.wmap81C450 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 450 50
#kernel_true V4.Data.wmap81C500 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 500 50
#kernel_true V4.Data.wmap81C550 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 550 50
#kernel_true V4.Data.wmap81C600 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 600 50
#kernel_true V4.Data.wmap81C650 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 650 25
#kernel_true V4.Data.wmap81C675 : batch (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 675 18
theorem V4.Data.wmap81 : Checked (full wr81 761287 750907) (atN hf) (project 750907 wf wy81 81) 693 := ⟨V4.Data.wmap81P,(join (join (join (verified V4.Data.wmap81C0) (join (verified V4.Data.wmap81C50) (verified V4.Data.wmap81C100))) (join (join (verified V4.Data.wmap81C150) (verified V4.Data.wmap81C200)) (join (verified V4.Data.wmap81C250) (verified V4.Data.wmap81C300)))) (join (join (join (verified V4.Data.wmap81C350) (verified V4.Data.wmap81C400)) (join (verified V4.Data.wmap81C450) (verified V4.Data.wmap81C500))) (join (join (verified V4.Data.wmap81C550) (verified V4.Data.wmap81C600)) (join (verified V4.Data.wmap81C650) (verified V4.Data.wmap81C675)))))⟩
