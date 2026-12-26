import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr7 "wr7"
#table V4.Data.wy7 "wy7" 10
#kernel_true V4.Data.wmap7P : (full wr7 761287 750907).ok
#kernel_true V4.Data.wmap7C0 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 0 50
#kernel_true V4.Data.wmap7C50 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 50 50
#kernel_true V4.Data.wmap7C100 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 100 50
#kernel_true V4.Data.wmap7C150 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 150 50
#kernel_true V4.Data.wmap7C200 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 200 50
#kernel_true V4.Data.wmap7C250 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 250 50
#kernel_true V4.Data.wmap7C300 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 300 50
#kernel_true V4.Data.wmap7C350 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 350 50
#kernel_true V4.Data.wmap7C400 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 400 50
#kernel_true V4.Data.wmap7C450 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 450 50
#kernel_true V4.Data.wmap7C500 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 500 50
#kernel_true V4.Data.wmap7C550 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 550 50
#kernel_true V4.Data.wmap7C600 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 600 50
#kernel_true V4.Data.wmap7C650 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 650 25
#kernel_true V4.Data.wmap7C675 : batch (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 675 18
theorem V4.Data.wmap7 : Checked (full wr7 761287 750907) (atN hf) (project 750907 wf wy7 7) 693 := ⟨V4.Data.wmap7P,(join (join (join (verified V4.Data.wmap7C0) (join (verified V4.Data.wmap7C50) (verified V4.Data.wmap7C100))) (join (join (verified V4.Data.wmap7C150) (verified V4.Data.wmap7C200)) (join (verified V4.Data.wmap7C250) (verified V4.Data.wmap7C300)))) (join (join (join (verified V4.Data.wmap7C350) (verified V4.Data.wmap7C400)) (join (verified V4.Data.wmap7C450) (verified V4.Data.wmap7C500))) (join (join (verified V4.Data.wmap7C550) (verified V4.Data.wmap7C600)) (join (verified V4.Data.wmap7C650) (verified V4.Data.wmap7C675)))))⟩
