import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr27 "wr27"
#table V4.Data.wy27 "wy27" 10
#kernel_true V4.Data.wmap27P : (full wr27 761287 750907).ok
#kernel_true V4.Data.wmap27C0 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 0 50
#kernel_true V4.Data.wmap27C50 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 50 50
#kernel_true V4.Data.wmap27C100 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 100 50
#kernel_true V4.Data.wmap27C150 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 150 50
#kernel_true V4.Data.wmap27C200 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 200 50
#kernel_true V4.Data.wmap27C250 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 250 50
#kernel_true V4.Data.wmap27C300 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 300 50
#kernel_true V4.Data.wmap27C350 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 350 50
#kernel_true V4.Data.wmap27C400 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 400 50
#kernel_true V4.Data.wmap27C450 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 450 50
#kernel_true V4.Data.wmap27C500 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 500 50
#kernel_true V4.Data.wmap27C550 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 550 50
#kernel_true V4.Data.wmap27C600 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 600 50
#kernel_true V4.Data.wmap27C650 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 650 25
#kernel_true V4.Data.wmap27C675 : batch (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 675 18
theorem V4.Data.wmap27 : Checked (full wr27 761287 750907) (atN hf) (project 750907 wf wy27 27) 693 := ⟨V4.Data.wmap27P,(join (join (join (verified V4.Data.wmap27C0) (join (verified V4.Data.wmap27C50) (verified V4.Data.wmap27C100))) (join (join (verified V4.Data.wmap27C150) (verified V4.Data.wmap27C200)) (join (verified V4.Data.wmap27C250) (verified V4.Data.wmap27C300)))) (join (join (join (verified V4.Data.wmap27C350) (verified V4.Data.wmap27C400)) (join (verified V4.Data.wmap27C450) (verified V4.Data.wmap27C500))) (join (join (verified V4.Data.wmap27C550) (verified V4.Data.wmap27C600)) (join (verified V4.Data.wmap27C650) (verified V4.Data.wmap27C675)))))⟩
