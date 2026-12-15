import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr54 "wr54"
#table V4.Data.wy54 "wy54" 10
#kernel_true V4.Data.wmap54P : (full wr54 761287 750907).ok
#kernel_true V4.Data.wmap54C0 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 0 50
#kernel_true V4.Data.wmap54C50 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 50 50
#kernel_true V4.Data.wmap54C100 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 100 50
#kernel_true V4.Data.wmap54C150 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 150 50
#kernel_true V4.Data.wmap54C200 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 200 50
#kernel_true V4.Data.wmap54C250 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 250 50
#kernel_true V4.Data.wmap54C300 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 300 50
#kernel_true V4.Data.wmap54C350 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 350 50
#kernel_true V4.Data.wmap54C400 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 400 50
#kernel_true V4.Data.wmap54C450 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 450 50
#kernel_true V4.Data.wmap54C500 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 500 50
#kernel_true V4.Data.wmap54C550 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 550 50
#kernel_true V4.Data.wmap54C600 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 600 50
#kernel_true V4.Data.wmap54C650 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 650 25
#kernel_true V4.Data.wmap54C675 : batch (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 675 18
theorem V4.Data.wmap54 : Checked (full wr54 761287 750907) (atN hf) (project 750907 wf wy54 54) 693 := ⟨V4.Data.wmap54P,(join (join (join (verified V4.Data.wmap54C0) (join (verified V4.Data.wmap54C50) (verified V4.Data.wmap54C100))) (join (join (verified V4.Data.wmap54C150) (verified V4.Data.wmap54C200)) (join (verified V4.Data.wmap54C250) (verified V4.Data.wmap54C300)))) (join (join (join (verified V4.Data.wmap54C350) (verified V4.Data.wmap54C400)) (join (verified V4.Data.wmap54C450) (verified V4.Data.wmap54C500))) (join (join (verified V4.Data.wmap54C550) (verified V4.Data.wmap54C600)) (join (verified V4.Data.wmap54C650) (verified V4.Data.wmap54C675)))))⟩
