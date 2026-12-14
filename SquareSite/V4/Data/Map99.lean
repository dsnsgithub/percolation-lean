import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr99 "wr99"
#table V4.Data.wy99 "wy99" 10
#kernel_true V4.Data.wmap99P : (full wr99 761287 750907).ok
#kernel_true V4.Data.wmap99C0 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 0 50
#kernel_true V4.Data.wmap99C50 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 50 50
#kernel_true V4.Data.wmap99C100 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 100 50
#kernel_true V4.Data.wmap99C150 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 150 50
#kernel_true V4.Data.wmap99C200 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 200 50
#kernel_true V4.Data.wmap99C250 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 250 50
#kernel_true V4.Data.wmap99C300 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 300 50
#kernel_true V4.Data.wmap99C350 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 350 50
#kernel_true V4.Data.wmap99C400 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 400 50
#kernel_true V4.Data.wmap99C450 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 450 50
#kernel_true V4.Data.wmap99C500 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 500 50
#kernel_true V4.Data.wmap99C550 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 550 50
#kernel_true V4.Data.wmap99C600 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 600 50
#kernel_true V4.Data.wmap99C650 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 650 25
#kernel_true V4.Data.wmap99C675 : batch (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 675 18
theorem V4.Data.wmap99 : Checked (full wr99 761287 750907) (atN hf) (project 750907 wf wy99 99) 693 := ⟨V4.Data.wmap99P,(join (join (join (verified V4.Data.wmap99C0) (join (verified V4.Data.wmap99C50) (verified V4.Data.wmap99C100))) (join (join (verified V4.Data.wmap99C150) (verified V4.Data.wmap99C200)) (join (verified V4.Data.wmap99C250) (verified V4.Data.wmap99C300)))) (join (join (join (verified V4.Data.wmap99C350) (verified V4.Data.wmap99C400)) (join (verified V4.Data.wmap99C450) (verified V4.Data.wmap99C500))) (join (join (verified V4.Data.wmap99C550) (verified V4.Data.wmap99C600)) (join (verified V4.Data.wmap99C650) (verified V4.Data.wmap99C675)))))⟩
