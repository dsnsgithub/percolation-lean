import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr22 "wr22"
#table V4.Data.wy22 "wy22" 10
#kernel_true V4.Data.wmap22P : (full wr22 761287 750907).ok
#kernel_true V4.Data.wmap22C0 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 0 50
#kernel_true V4.Data.wmap22C50 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 50 50
#kernel_true V4.Data.wmap22C100 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 100 50
#kernel_true V4.Data.wmap22C150 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 150 50
#kernel_true V4.Data.wmap22C200 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 200 50
#kernel_true V4.Data.wmap22C250 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 250 50
#kernel_true V4.Data.wmap22C300 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 300 50
#kernel_true V4.Data.wmap22C350 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 350 50
#kernel_true V4.Data.wmap22C400 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 400 50
#kernel_true V4.Data.wmap22C450 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 450 50
#kernel_true V4.Data.wmap22C500 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 500 50
#kernel_true V4.Data.wmap22C550 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 550 50
#kernel_true V4.Data.wmap22C600 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 600 50
#kernel_true V4.Data.wmap22C650 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 650 25
#kernel_true V4.Data.wmap22C675 : batch (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 675 18
theorem V4.Data.wmap22 : Checked (full wr22 761287 750907) (atN hf) (project 750907 wf wy22 22) 693 := ⟨V4.Data.wmap22P,(join (join (join (verified V4.Data.wmap22C0) (join (verified V4.Data.wmap22C50) (verified V4.Data.wmap22C100))) (join (join (verified V4.Data.wmap22C150) (verified V4.Data.wmap22C200)) (join (verified V4.Data.wmap22C250) (verified V4.Data.wmap22C300)))) (join (join (join (verified V4.Data.wmap22C350) (verified V4.Data.wmap22C400)) (join (verified V4.Data.wmap22C450) (verified V4.Data.wmap22C500))) (join (join (verified V4.Data.wmap22C550) (verified V4.Data.wmap22C600)) (join (verified V4.Data.wmap22C650) (verified V4.Data.wmap22C675)))))⟩
