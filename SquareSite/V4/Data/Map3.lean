import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr3 "wr3"
#table V4.Data.wy3 "wy3" 10
#kernel_true V4.Data.wmap3P : (full wr3 761287 750907).ok
#kernel_true V4.Data.wmap3C0 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 0 50
#kernel_true V4.Data.wmap3C50 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 50 50
#kernel_true V4.Data.wmap3C100 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 100 50
#kernel_true V4.Data.wmap3C150 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 150 50
#kernel_true V4.Data.wmap3C200 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 200 50
#kernel_true V4.Data.wmap3C250 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 250 50
#kernel_true V4.Data.wmap3C300 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 300 50
#kernel_true V4.Data.wmap3C350 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 350 50
#kernel_true V4.Data.wmap3C400 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 400 50
#kernel_true V4.Data.wmap3C450 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 450 50
#kernel_true V4.Data.wmap3C500 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 500 50
#kernel_true V4.Data.wmap3C550 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 550 50
#kernel_true V4.Data.wmap3C600 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 600 50
#kernel_true V4.Data.wmap3C650 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 650 25
#kernel_true V4.Data.wmap3C675 : batch (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 675 18
theorem V4.Data.wmap3 : Checked (full wr3 761287 750907) (atN hf) (project 750907 wf wy3 3) 693 := ⟨V4.Data.wmap3P,(join (join (join (verified V4.Data.wmap3C0) (join (verified V4.Data.wmap3C50) (verified V4.Data.wmap3C100))) (join (join (verified V4.Data.wmap3C150) (verified V4.Data.wmap3C200)) (join (verified V4.Data.wmap3C250) (verified V4.Data.wmap3C300)))) (join (join (join (verified V4.Data.wmap3C350) (verified V4.Data.wmap3C400)) (join (verified V4.Data.wmap3C450) (verified V4.Data.wmap3C500))) (join (join (verified V4.Data.wmap3C550) (verified V4.Data.wmap3C600)) (join (verified V4.Data.wmap3C650) (verified V4.Data.wmap3C675)))))⟩
