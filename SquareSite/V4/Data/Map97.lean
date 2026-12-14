import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr97 "wr97"
#table V4.Data.wy97 "wy97" 10
#kernel_true V4.Data.wmap97P : (full wr97 761287 750907).ok
#kernel_true V4.Data.wmap97C0 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 0 50
#kernel_true V4.Data.wmap97C50 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 50 50
#kernel_true V4.Data.wmap97C100 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 100 50
#kernel_true V4.Data.wmap97C150 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 150 50
#kernel_true V4.Data.wmap97C200 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 200 50
#kernel_true V4.Data.wmap97C250 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 250 50
#kernel_true V4.Data.wmap97C300 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 300 50
#kernel_true V4.Data.wmap97C350 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 350 50
#kernel_true V4.Data.wmap97C400 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 400 50
#kernel_true V4.Data.wmap97C450 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 450 50
#kernel_true V4.Data.wmap97C500 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 500 50
#kernel_true V4.Data.wmap97C550 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 550 50
#kernel_true V4.Data.wmap97C600 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 600 50
#kernel_true V4.Data.wmap97C650 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 650 25
#kernel_true V4.Data.wmap97C675 : batch (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 675 18
theorem V4.Data.wmap97 : Checked (full wr97 761287 750907) (atN hf) (project 750907 wf wy97 97) 693 := ⟨V4.Data.wmap97P,(join (join (join (verified V4.Data.wmap97C0) (join (verified V4.Data.wmap97C50) (verified V4.Data.wmap97C100))) (join (join (verified V4.Data.wmap97C150) (verified V4.Data.wmap97C200)) (join (verified V4.Data.wmap97C250) (verified V4.Data.wmap97C300)))) (join (join (join (verified V4.Data.wmap97C350) (verified V4.Data.wmap97C400)) (join (verified V4.Data.wmap97C450) (verified V4.Data.wmap97C500))) (join (join (verified V4.Data.wmap97C550) (verified V4.Data.wmap97C600)) (join (verified V4.Data.wmap97C650) (verified V4.Data.wmap97C675)))))⟩
