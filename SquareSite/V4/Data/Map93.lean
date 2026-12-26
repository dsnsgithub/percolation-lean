import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr93 "wr93"
#table V4.Data.wy93 "wy93" 10
#kernel_true V4.Data.wmap93P : (full wr93 761287 750907).ok
#kernel_true V4.Data.wmap93C0 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 0 50
#kernel_true V4.Data.wmap93C50 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 50 50
#kernel_true V4.Data.wmap93C100 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 100 50
#kernel_true V4.Data.wmap93C150 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 150 50
#kernel_true V4.Data.wmap93C200 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 200 50
#kernel_true V4.Data.wmap93C250 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 250 50
#kernel_true V4.Data.wmap93C300 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 300 50
#kernel_true V4.Data.wmap93C350 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 350 50
#kernel_true V4.Data.wmap93C400 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 400 50
#kernel_true V4.Data.wmap93C450 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 450 50
#kernel_true V4.Data.wmap93C500 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 500 50
#kernel_true V4.Data.wmap93C550 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 550 50
#kernel_true V4.Data.wmap93C600 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 600 50
#kernel_true V4.Data.wmap93C650 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 650 25
#kernel_true V4.Data.wmap93C675 : batch (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 675 18
theorem V4.Data.wmap93 : Checked (full wr93 761287 750907) (atN hf) (project 750907 wf wy93 93) 693 := ⟨V4.Data.wmap93P,(join (join (join (verified V4.Data.wmap93C0) (join (verified V4.Data.wmap93C50) (verified V4.Data.wmap93C100))) (join (join (verified V4.Data.wmap93C150) (verified V4.Data.wmap93C200)) (join (verified V4.Data.wmap93C250) (verified V4.Data.wmap93C300)))) (join (join (join (verified V4.Data.wmap93C350) (verified V4.Data.wmap93C400)) (join (verified V4.Data.wmap93C450) (verified V4.Data.wmap93C500))) (join (join (verified V4.Data.wmap93C550) (verified V4.Data.wmap93C600)) (join (verified V4.Data.wmap93C650) (verified V4.Data.wmap93C675)))))⟩
