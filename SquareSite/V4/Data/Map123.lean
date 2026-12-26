import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr123 "wr123"
#table V4.Data.wy123 "wy123" 10
#kernel_true V4.Data.wmap123P : (full wr123 761287 750907).ok
#kernel_true V4.Data.wmap123C0 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 0 50
#kernel_true V4.Data.wmap123C50 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 50 50
#kernel_true V4.Data.wmap123C100 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 100 50
#kernel_true V4.Data.wmap123C150 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 150 50
#kernel_true V4.Data.wmap123C200 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 200 50
#kernel_true V4.Data.wmap123C250 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 250 50
#kernel_true V4.Data.wmap123C300 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 300 50
#kernel_true V4.Data.wmap123C350 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 350 50
#kernel_true V4.Data.wmap123C400 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 400 50
#kernel_true V4.Data.wmap123C450 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 450 50
#kernel_true V4.Data.wmap123C500 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 500 50
#kernel_true V4.Data.wmap123C550 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 550 50
#kernel_true V4.Data.wmap123C600 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 600 50
#kernel_true V4.Data.wmap123C650 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 650 25
#kernel_true V4.Data.wmap123C675 : batch (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 675 18
theorem V4.Data.wmap123 : Checked (full wr123 761287 750907) (atN hf) (project 750907 wf wy123 123) 693 := ⟨V4.Data.wmap123P,(join (join (join (verified V4.Data.wmap123C0) (join (verified V4.Data.wmap123C50) (verified V4.Data.wmap123C100))) (join (join (verified V4.Data.wmap123C150) (verified V4.Data.wmap123C200)) (join (verified V4.Data.wmap123C250) (verified V4.Data.wmap123C300)))) (join (join (join (verified V4.Data.wmap123C350) (verified V4.Data.wmap123C400)) (join (verified V4.Data.wmap123C450) (verified V4.Data.wmap123C500))) (join (join (verified V4.Data.wmap123C550) (verified V4.Data.wmap123C600)) (join (verified V4.Data.wmap123C650) (verified V4.Data.wmap123C675)))))⟩
