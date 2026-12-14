import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr112 "wr112"
#table V4.Data.wy112 "wy112" 10
#kernel_true V4.Data.wmap112P : (full wr112 761287 750907).ok
#kernel_true V4.Data.wmap112C0 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 0 50
#kernel_true V4.Data.wmap112C50 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 50 50
#kernel_true V4.Data.wmap112C100 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 100 50
#kernel_true V4.Data.wmap112C150 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 150 50
#kernel_true V4.Data.wmap112C200 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 200 50
#kernel_true V4.Data.wmap112C250 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 250 50
#kernel_true V4.Data.wmap112C300 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 300 50
#kernel_true V4.Data.wmap112C350 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 350 50
#kernel_true V4.Data.wmap112C400 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 400 50
#kernel_true V4.Data.wmap112C450 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 450 50
#kernel_true V4.Data.wmap112C500 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 500 50
#kernel_true V4.Data.wmap112C550 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 550 50
#kernel_true V4.Data.wmap112C600 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 600 50
#kernel_true V4.Data.wmap112C650 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 650 25
#kernel_true V4.Data.wmap112C675 : batch (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 675 18
theorem V4.Data.wmap112 : Checked (full wr112 761287 750907) (atN hf) (project 750907 wf wy112 112) 693 := ⟨V4.Data.wmap112P,(join (join (join (verified V4.Data.wmap112C0) (join (verified V4.Data.wmap112C50) (verified V4.Data.wmap112C100))) (join (join (verified V4.Data.wmap112C150) (verified V4.Data.wmap112C200)) (join (verified V4.Data.wmap112C250) (verified V4.Data.wmap112C300)))) (join (join (join (verified V4.Data.wmap112C350) (verified V4.Data.wmap112C400)) (join (verified V4.Data.wmap112C450) (verified V4.Data.wmap112C500))) (join (join (verified V4.Data.wmap112C550) (verified V4.Data.wmap112C600)) (join (verified V4.Data.wmap112C650) (verified V4.Data.wmap112C675)))))⟩
