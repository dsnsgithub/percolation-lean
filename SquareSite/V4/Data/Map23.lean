import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr23 "wr23"
#table V4.Data.wy23 "wy23" 10
#kernel_true V4.Data.wmap23P : (full wr23 761287 750907).ok
#kernel_true V4.Data.wmap23C0 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 0 50
#kernel_true V4.Data.wmap23C50 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 50 50
#kernel_true V4.Data.wmap23C100 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 100 50
#kernel_true V4.Data.wmap23C150 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 150 50
#kernel_true V4.Data.wmap23C200 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 200 50
#kernel_true V4.Data.wmap23C250 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 250 50
#kernel_true V4.Data.wmap23C300 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 300 50
#kernel_true V4.Data.wmap23C350 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 350 50
#kernel_true V4.Data.wmap23C400 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 400 50
#kernel_true V4.Data.wmap23C450 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 450 50
#kernel_true V4.Data.wmap23C500 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 500 50
#kernel_true V4.Data.wmap23C550 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 550 50
#kernel_true V4.Data.wmap23C600 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 600 50
#kernel_true V4.Data.wmap23C650 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 650 25
#kernel_true V4.Data.wmap23C675 : batch (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 675 18
theorem V4.Data.wmap23 : Checked (full wr23 761287 750907) (atN hf) (project 750907 wf wy23 23) 693 := ⟨V4.Data.wmap23P,(join (join (join (verified V4.Data.wmap23C0) (join (verified V4.Data.wmap23C50) (verified V4.Data.wmap23C100))) (join (join (verified V4.Data.wmap23C150) (verified V4.Data.wmap23C200)) (join (verified V4.Data.wmap23C250) (verified V4.Data.wmap23C300)))) (join (join (join (verified V4.Data.wmap23C350) (verified V4.Data.wmap23C400)) (join (verified V4.Data.wmap23C450) (verified V4.Data.wmap23C500))) (join (join (verified V4.Data.wmap23C550) (verified V4.Data.wmap23C600)) (join (verified V4.Data.wmap23C650) (verified V4.Data.wmap23C675)))))⟩
