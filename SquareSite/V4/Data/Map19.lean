import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr19 "wr19"
#table V4.Data.wy19 "wy19" 10
#kernel_true V4.Data.wmap19P : (full wr19 761287 750907).ok
#kernel_true V4.Data.wmap19C0 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 0 50
#kernel_true V4.Data.wmap19C50 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 50 50
#kernel_true V4.Data.wmap19C100 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 100 50
#kernel_true V4.Data.wmap19C150 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 150 50
#kernel_true V4.Data.wmap19C200 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 200 50
#kernel_true V4.Data.wmap19C250 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 250 50
#kernel_true V4.Data.wmap19C300 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 300 50
#kernel_true V4.Data.wmap19C350 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 350 50
#kernel_true V4.Data.wmap19C400 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 400 50
#kernel_true V4.Data.wmap19C450 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 450 50
#kernel_true V4.Data.wmap19C500 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 500 50
#kernel_true V4.Data.wmap19C550 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 550 50
#kernel_true V4.Data.wmap19C600 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 600 50
#kernel_true V4.Data.wmap19C650 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 650 25
#kernel_true V4.Data.wmap19C675 : batch (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 675 18
theorem V4.Data.wmap19 : Checked (full wr19 761287 750907) (atN hf) (project 750907 wf wy19 19) 693 := ⟨V4.Data.wmap19P,(join (join (join (verified V4.Data.wmap19C0) (join (verified V4.Data.wmap19C50) (verified V4.Data.wmap19C100))) (join (join (verified V4.Data.wmap19C150) (verified V4.Data.wmap19C200)) (join (verified V4.Data.wmap19C250) (verified V4.Data.wmap19C300)))) (join (join (join (verified V4.Data.wmap19C350) (verified V4.Data.wmap19C400)) (join (verified V4.Data.wmap19C450) (verified V4.Data.wmap19C500))) (join (join (verified V4.Data.wmap19C550) (verified V4.Data.wmap19C600)) (join (verified V4.Data.wmap19C650) (verified V4.Data.wmap19C675)))))⟩
