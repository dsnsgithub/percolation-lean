import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr10 "wr10"
#table V4.Data.wy10 "wy10" 10
#kernel_true V4.Data.wmap10P : (full wr10 761287 750907).ok
#kernel_true V4.Data.wmap10C0 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 0 50
#kernel_true V4.Data.wmap10C50 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 50 50
#kernel_true V4.Data.wmap10C100 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 100 50
#kernel_true V4.Data.wmap10C150 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 150 50
#kernel_true V4.Data.wmap10C200 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 200 50
#kernel_true V4.Data.wmap10C250 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 250 50
#kernel_true V4.Data.wmap10C300 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 300 50
#kernel_true V4.Data.wmap10C350 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 350 50
#kernel_true V4.Data.wmap10C400 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 400 50
#kernel_true V4.Data.wmap10C450 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 450 50
#kernel_true V4.Data.wmap10C500 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 500 50
#kernel_true V4.Data.wmap10C550 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 550 50
#kernel_true V4.Data.wmap10C600 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 600 50
#kernel_true V4.Data.wmap10C650 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 650 25
#kernel_true V4.Data.wmap10C675 : batch (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 675 18
theorem V4.Data.wmap10 : Checked (full wr10 761287 750907) (atN hf) (project 750907 wf wy10 10) 693 := ⟨V4.Data.wmap10P,(join (join (join (verified V4.Data.wmap10C0) (join (verified V4.Data.wmap10C50) (verified V4.Data.wmap10C100))) (join (join (verified V4.Data.wmap10C150) (verified V4.Data.wmap10C200)) (join (verified V4.Data.wmap10C250) (verified V4.Data.wmap10C300)))) (join (join (join (verified V4.Data.wmap10C350) (verified V4.Data.wmap10C400)) (join (verified V4.Data.wmap10C450) (verified V4.Data.wmap10C500))) (join (join (verified V4.Data.wmap10C550) (verified V4.Data.wmap10C600)) (join (verified V4.Data.wmap10C650) (verified V4.Data.wmap10C675)))))⟩
