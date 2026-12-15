import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr113 "wr113"
#table V4.Data.wy113 "wy113" 10
#kernel_true V4.Data.wmap113P : (full wr113 761287 750907).ok
#kernel_true V4.Data.wmap113C0 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 0 50
#kernel_true V4.Data.wmap113C50 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 50 50
#kernel_true V4.Data.wmap113C100 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 100 50
#kernel_true V4.Data.wmap113C150 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 150 50
#kernel_true V4.Data.wmap113C200 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 200 50
#kernel_true V4.Data.wmap113C250 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 250 50
#kernel_true V4.Data.wmap113C300 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 300 50
#kernel_true V4.Data.wmap113C350 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 350 50
#kernel_true V4.Data.wmap113C400 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 400 50
#kernel_true V4.Data.wmap113C450 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 450 50
#kernel_true V4.Data.wmap113C500 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 500 50
#kernel_true V4.Data.wmap113C550 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 550 50
#kernel_true V4.Data.wmap113C600 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 600 50
#kernel_true V4.Data.wmap113C650 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 650 25
#kernel_true V4.Data.wmap113C675 : batch (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 675 18
theorem V4.Data.wmap113 : Checked (full wr113 761287 750907) (atN hf) (project 750907 wf wy113 113) 693 := ⟨V4.Data.wmap113P,(join (join (join (verified V4.Data.wmap113C0) (join (verified V4.Data.wmap113C50) (verified V4.Data.wmap113C100))) (join (join (verified V4.Data.wmap113C150) (verified V4.Data.wmap113C200)) (join (verified V4.Data.wmap113C250) (verified V4.Data.wmap113C300)))) (join (join (join (verified V4.Data.wmap113C350) (verified V4.Data.wmap113C400)) (join (verified V4.Data.wmap113C450) (verified V4.Data.wmap113C500))) (join (join (verified V4.Data.wmap113C550) (verified V4.Data.wmap113C600)) (join (verified V4.Data.wmap113C650) (verified V4.Data.wmap113C675)))))⟩
