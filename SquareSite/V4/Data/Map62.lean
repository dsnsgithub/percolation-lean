import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr62 "wr62"
#table V4.Data.wy62 "wy62" 10
#kernel_true V4.Data.wmap62P : (full wr62 761287 750907).ok
#kernel_true V4.Data.wmap62C0 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 0 50
#kernel_true V4.Data.wmap62C50 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 50 50
#kernel_true V4.Data.wmap62C100 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 100 50
#kernel_true V4.Data.wmap62C150 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 150 50
#kernel_true V4.Data.wmap62C200 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 200 50
#kernel_true V4.Data.wmap62C250 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 250 50
#kernel_true V4.Data.wmap62C300 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 300 50
#kernel_true V4.Data.wmap62C350 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 350 50
#kernel_true V4.Data.wmap62C400 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 400 50
#kernel_true V4.Data.wmap62C450 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 450 50
#kernel_true V4.Data.wmap62C500 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 500 50
#kernel_true V4.Data.wmap62C550 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 550 50
#kernel_true V4.Data.wmap62C600 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 600 50
#kernel_true V4.Data.wmap62C650 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 650 25
#kernel_true V4.Data.wmap62C675 : batch (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 675 18
theorem V4.Data.wmap62 : Checked (full wr62 761287 750907) (atN hf) (project 750907 wf wy62 62) 693 := ⟨V4.Data.wmap62P,(join (join (join (verified V4.Data.wmap62C0) (join (verified V4.Data.wmap62C50) (verified V4.Data.wmap62C100))) (join (join (verified V4.Data.wmap62C150) (verified V4.Data.wmap62C200)) (join (verified V4.Data.wmap62C250) (verified V4.Data.wmap62C300)))) (join (join (join (verified V4.Data.wmap62C350) (verified V4.Data.wmap62C400)) (join (verified V4.Data.wmap62C450) (verified V4.Data.wmap62C500))) (join (join (verified V4.Data.wmap62C550) (verified V4.Data.wmap62C600)) (join (verified V4.Data.wmap62C650) (verified V4.Data.wmap62C675)))))⟩
