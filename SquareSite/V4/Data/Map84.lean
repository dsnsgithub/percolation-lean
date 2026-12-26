import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr84 "wr84"
#table V4.Data.wy84 "wy84" 10
#kernel_true V4.Data.wmap84P : (full wr84 761287 750907).ok
#kernel_true V4.Data.wmap84C0 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 0 50
#kernel_true V4.Data.wmap84C50 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 50 50
#kernel_true V4.Data.wmap84C100 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 100 50
#kernel_true V4.Data.wmap84C150 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 150 50
#kernel_true V4.Data.wmap84C200 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 200 50
#kernel_true V4.Data.wmap84C250 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 250 50
#kernel_true V4.Data.wmap84C300 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 300 50
#kernel_true V4.Data.wmap84C350 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 350 50
#kernel_true V4.Data.wmap84C400 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 400 50
#kernel_true V4.Data.wmap84C450 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 450 50
#kernel_true V4.Data.wmap84C500 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 500 50
#kernel_true V4.Data.wmap84C550 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 550 50
#kernel_true V4.Data.wmap84C600 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 600 50
#kernel_true V4.Data.wmap84C650 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 650 25
#kernel_true V4.Data.wmap84C675 : batch (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 675 18
theorem V4.Data.wmap84 : Checked (full wr84 761287 750907) (atN hf) (project 750907 wf wy84 84) 693 := ⟨V4.Data.wmap84P,(join (join (join (verified V4.Data.wmap84C0) (join (verified V4.Data.wmap84C50) (verified V4.Data.wmap84C100))) (join (join (verified V4.Data.wmap84C150) (verified V4.Data.wmap84C200)) (join (verified V4.Data.wmap84C250) (verified V4.Data.wmap84C300)))) (join (join (join (verified V4.Data.wmap84C350) (verified V4.Data.wmap84C400)) (join (verified V4.Data.wmap84C450) (verified V4.Data.wmap84C500))) (join (join (verified V4.Data.wmap84C550) (verified V4.Data.wmap84C600)) (join (verified V4.Data.wmap84C650) (verified V4.Data.wmap84C675)))))⟩
