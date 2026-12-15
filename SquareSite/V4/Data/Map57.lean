import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr57 "wr57"
#table V4.Data.wy57 "wy57" 10
#kernel_true V4.Data.wmap57P : (full wr57 761287 750907).ok
#kernel_true V4.Data.wmap57C0 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 0 50
#kernel_true V4.Data.wmap57C50 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 50 50
#kernel_true V4.Data.wmap57C100 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 100 50
#kernel_true V4.Data.wmap57C150 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 150 50
#kernel_true V4.Data.wmap57C200 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 200 50
#kernel_true V4.Data.wmap57C250 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 250 50
#kernel_true V4.Data.wmap57C300 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 300 50
#kernel_true V4.Data.wmap57C350 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 350 50
#kernel_true V4.Data.wmap57C400 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 400 50
#kernel_true V4.Data.wmap57C450 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 450 50
#kernel_true V4.Data.wmap57C500 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 500 50
#kernel_true V4.Data.wmap57C550 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 550 50
#kernel_true V4.Data.wmap57C600 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 600 50
#kernel_true V4.Data.wmap57C650 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 650 25
#kernel_true V4.Data.wmap57C675 : batch (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 675 18
theorem V4.Data.wmap57 : Checked (full wr57 761287 750907) (atN hf) (project 750907 wf wy57 57) 693 := ⟨V4.Data.wmap57P,(join (join (join (verified V4.Data.wmap57C0) (join (verified V4.Data.wmap57C50) (verified V4.Data.wmap57C100))) (join (join (verified V4.Data.wmap57C150) (verified V4.Data.wmap57C200)) (join (verified V4.Data.wmap57C250) (verified V4.Data.wmap57C300)))) (join (join (join (verified V4.Data.wmap57C350) (verified V4.Data.wmap57C400)) (join (verified V4.Data.wmap57C450) (verified V4.Data.wmap57C500))) (join (join (verified V4.Data.wmap57C550) (verified V4.Data.wmap57C600)) (join (verified V4.Data.wmap57C650) (verified V4.Data.wmap57C675)))))⟩
