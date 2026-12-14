import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr45 "wr45"
#table V4.Data.wy45 "wy45" 10
#kernel_true V4.Data.wmap45P : (full wr45 761287 750907).ok
#kernel_true V4.Data.wmap45C0 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 0 50
#kernel_true V4.Data.wmap45C50 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 50 50
#kernel_true V4.Data.wmap45C100 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 100 50
#kernel_true V4.Data.wmap45C150 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 150 50
#kernel_true V4.Data.wmap45C200 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 200 50
#kernel_true V4.Data.wmap45C250 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 250 50
#kernel_true V4.Data.wmap45C300 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 300 50
#kernel_true V4.Data.wmap45C350 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 350 50
#kernel_true V4.Data.wmap45C400 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 400 50
#kernel_true V4.Data.wmap45C450 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 450 50
#kernel_true V4.Data.wmap45C500 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 500 50
#kernel_true V4.Data.wmap45C550 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 550 50
#kernel_true V4.Data.wmap45C600 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 600 50
#kernel_true V4.Data.wmap45C650 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 650 25
#kernel_true V4.Data.wmap45C675 : batch (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 675 18
theorem V4.Data.wmap45 : Checked (full wr45 761287 750907) (atN hf) (project 750907 wf wy45 45) 693 := ⟨V4.Data.wmap45P,(join (join (join (verified V4.Data.wmap45C0) (join (verified V4.Data.wmap45C50) (verified V4.Data.wmap45C100))) (join (join (verified V4.Data.wmap45C150) (verified V4.Data.wmap45C200)) (join (verified V4.Data.wmap45C250) (verified V4.Data.wmap45C300)))) (join (join (join (verified V4.Data.wmap45C350) (verified V4.Data.wmap45C400)) (join (verified V4.Data.wmap45C450) (verified V4.Data.wmap45C500))) (join (join (verified V4.Data.wmap45C550) (verified V4.Data.wmap45C600)) (join (verified V4.Data.wmap45C650) (verified V4.Data.wmap45C675)))))⟩
