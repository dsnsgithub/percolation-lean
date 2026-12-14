import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr88 "wr88"
#table V4.Data.wy88 "wy88" 10
#kernel_true V4.Data.wmap88P : (full wr88 761287 750907).ok
#kernel_true V4.Data.wmap88C0 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 0 50
#kernel_true V4.Data.wmap88C50 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 50 50
#kernel_true V4.Data.wmap88C100 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 100 50
#kernel_true V4.Data.wmap88C150 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 150 50
#kernel_true V4.Data.wmap88C200 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 200 50
#kernel_true V4.Data.wmap88C250 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 250 50
#kernel_true V4.Data.wmap88C300 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 300 50
#kernel_true V4.Data.wmap88C350 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 350 50
#kernel_true V4.Data.wmap88C400 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 400 50
#kernel_true V4.Data.wmap88C450 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 450 50
#kernel_true V4.Data.wmap88C500 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 500 50
#kernel_true V4.Data.wmap88C550 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 550 50
#kernel_true V4.Data.wmap88C600 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 600 50
#kernel_true V4.Data.wmap88C650 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 650 25
#kernel_true V4.Data.wmap88C675 : batch (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 675 18
theorem V4.Data.wmap88 : Checked (full wr88 761287 750907) (atN hf) (project 750907 wf wy88 88) 693 := ⟨V4.Data.wmap88P,(join (join (join (verified V4.Data.wmap88C0) (join (verified V4.Data.wmap88C50) (verified V4.Data.wmap88C100))) (join (join (verified V4.Data.wmap88C150) (verified V4.Data.wmap88C200)) (join (verified V4.Data.wmap88C250) (verified V4.Data.wmap88C300)))) (join (join (join (verified V4.Data.wmap88C350) (verified V4.Data.wmap88C400)) (join (verified V4.Data.wmap88C450) (verified V4.Data.wmap88C500))) (join (join (verified V4.Data.wmap88C550) (verified V4.Data.wmap88C600)) (join (verified V4.Data.wmap88C650) (verified V4.Data.wmap88C675)))))⟩
