import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr61 "wr61"
#table V4.Data.wy61 "wy61" 10
#kernel_true V4.Data.wmap61P : (full wr61 761287 750907).ok
#kernel_true V4.Data.wmap61C0 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 0 50
#kernel_true V4.Data.wmap61C50 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 50 50
#kernel_true V4.Data.wmap61C100 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 100 50
#kernel_true V4.Data.wmap61C150 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 150 50
#kernel_true V4.Data.wmap61C200 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 200 50
#kernel_true V4.Data.wmap61C250 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 250 50
#kernel_true V4.Data.wmap61C300 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 300 50
#kernel_true V4.Data.wmap61C350 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 350 50
#kernel_true V4.Data.wmap61C400 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 400 50
#kernel_true V4.Data.wmap61C450 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 450 50
#kernel_true V4.Data.wmap61C500 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 500 50
#kernel_true V4.Data.wmap61C550 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 550 50
#kernel_true V4.Data.wmap61C600 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 600 50
#kernel_true V4.Data.wmap61C650 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 650 25
#kernel_true V4.Data.wmap61C675 : batch (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 675 18
theorem V4.Data.wmap61 : Checked (full wr61 761287 750907) (atN hf) (project 750907 wf wy61 61) 693 := ⟨V4.Data.wmap61P,(join (join (join (verified V4.Data.wmap61C0) (join (verified V4.Data.wmap61C50) (verified V4.Data.wmap61C100))) (join (join (verified V4.Data.wmap61C150) (verified V4.Data.wmap61C200)) (join (verified V4.Data.wmap61C250) (verified V4.Data.wmap61C300)))) (join (join (join (verified V4.Data.wmap61C350) (verified V4.Data.wmap61C400)) (join (verified V4.Data.wmap61C450) (verified V4.Data.wmap61C500))) (join (join (verified V4.Data.wmap61C550) (verified V4.Data.wmap61C600)) (join (verified V4.Data.wmap61C650) (verified V4.Data.wmap61C675)))))⟩
