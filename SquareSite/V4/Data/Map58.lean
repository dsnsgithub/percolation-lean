import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr58 "wr58"
#table V4.Data.wy58 "wy58" 10
#kernel_true V4.Data.wmap58P : (full wr58 761287 750907).ok
#kernel_true V4.Data.wmap58C0 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 0 50
#kernel_true V4.Data.wmap58C50 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 50 50
#kernel_true V4.Data.wmap58C100 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 100 50
#kernel_true V4.Data.wmap58C150 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 150 50
#kernel_true V4.Data.wmap58C200 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 200 50
#kernel_true V4.Data.wmap58C250 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 250 50
#kernel_true V4.Data.wmap58C300 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 300 50
#kernel_true V4.Data.wmap58C350 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 350 50
#kernel_true V4.Data.wmap58C400 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 400 50
#kernel_true V4.Data.wmap58C450 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 450 50
#kernel_true V4.Data.wmap58C500 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 500 50
#kernel_true V4.Data.wmap58C550 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 550 50
#kernel_true V4.Data.wmap58C600 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 600 50
#kernel_true V4.Data.wmap58C650 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 650 25
#kernel_true V4.Data.wmap58C675 : batch (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 675 18
theorem V4.Data.wmap58 : Checked (full wr58 761287 750907) (atN hf) (project 750907 wf wy58 58) 693 := ⟨V4.Data.wmap58P,(join (join (join (verified V4.Data.wmap58C0) (join (verified V4.Data.wmap58C50) (verified V4.Data.wmap58C100))) (join (join (verified V4.Data.wmap58C150) (verified V4.Data.wmap58C200)) (join (verified V4.Data.wmap58C250) (verified V4.Data.wmap58C300)))) (join (join (join (verified V4.Data.wmap58C350) (verified V4.Data.wmap58C400)) (join (verified V4.Data.wmap58C450) (verified V4.Data.wmap58C500))) (join (join (verified V4.Data.wmap58C550) (verified V4.Data.wmap58C600)) (join (verified V4.Data.wmap58C650) (verified V4.Data.wmap58C675)))))⟩
