import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr63 "wr63"
#table V4.Data.wy63 "wy63" 10
#kernel_true V4.Data.wmap63P : (full wr63 761287 750907).ok
#kernel_true V4.Data.wmap63C0 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 0 50
#kernel_true V4.Data.wmap63C50 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 50 50
#kernel_true V4.Data.wmap63C100 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 100 50
#kernel_true V4.Data.wmap63C150 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 150 50
#kernel_true V4.Data.wmap63C200 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 200 50
#kernel_true V4.Data.wmap63C250 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 250 50
#kernel_true V4.Data.wmap63C300 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 300 50
#kernel_true V4.Data.wmap63C350 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 350 50
#kernel_true V4.Data.wmap63C400 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 400 50
#kernel_true V4.Data.wmap63C450 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 450 50
#kernel_true V4.Data.wmap63C500 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 500 50
#kernel_true V4.Data.wmap63C550 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 550 50
#kernel_true V4.Data.wmap63C600 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 600 50
#kernel_true V4.Data.wmap63C650 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 650 25
#kernel_true V4.Data.wmap63C675 : batch (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 675 18
theorem V4.Data.wmap63 : Checked (full wr63 761287 750907) (atN hf) (project 750907 wf wy63 63) 693 := ⟨V4.Data.wmap63P,(join (join (join (verified V4.Data.wmap63C0) (join (verified V4.Data.wmap63C50) (verified V4.Data.wmap63C100))) (join (join (verified V4.Data.wmap63C150) (verified V4.Data.wmap63C200)) (join (verified V4.Data.wmap63C250) (verified V4.Data.wmap63C300)))) (join (join (join (verified V4.Data.wmap63C350) (verified V4.Data.wmap63C400)) (join (verified V4.Data.wmap63C450) (verified V4.Data.wmap63C500))) (join (join (verified V4.Data.wmap63C550) (verified V4.Data.wmap63C600)) (join (verified V4.Data.wmap63C650) (verified V4.Data.wmap63C675)))))⟩
