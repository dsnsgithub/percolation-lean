import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr105 "wr105"
#table V4.Data.wy105 "wy105" 10
#kernel_true V4.Data.wmap105P : (full wr105 761287 750907).ok
#kernel_true V4.Data.wmap105C0 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 0 50
#kernel_true V4.Data.wmap105C50 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 50 50
#kernel_true V4.Data.wmap105C100 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 100 50
#kernel_true V4.Data.wmap105C150 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 150 50
#kernel_true V4.Data.wmap105C200 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 200 50
#kernel_true V4.Data.wmap105C250 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 250 50
#kernel_true V4.Data.wmap105C300 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 300 50
#kernel_true V4.Data.wmap105C350 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 350 50
#kernel_true V4.Data.wmap105C400 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 400 50
#kernel_true V4.Data.wmap105C450 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 450 50
#kernel_true V4.Data.wmap105C500 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 500 50
#kernel_true V4.Data.wmap105C550 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 550 50
#kernel_true V4.Data.wmap105C600 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 600 50
#kernel_true V4.Data.wmap105C650 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 650 25
#kernel_true V4.Data.wmap105C675 : batch (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 675 18
theorem V4.Data.wmap105 : Checked (full wr105 761287 750907) (atN hf) (project 750907 wf wy105 105) 693 := ⟨V4.Data.wmap105P,(join (join (join (verified V4.Data.wmap105C0) (join (verified V4.Data.wmap105C50) (verified V4.Data.wmap105C100))) (join (join (verified V4.Data.wmap105C150) (verified V4.Data.wmap105C200)) (join (verified V4.Data.wmap105C250) (verified V4.Data.wmap105C300)))) (join (join (join (verified V4.Data.wmap105C350) (verified V4.Data.wmap105C400)) (join (verified V4.Data.wmap105C450) (verified V4.Data.wmap105C500))) (join (join (verified V4.Data.wmap105C550) (verified V4.Data.wmap105C600)) (join (verified V4.Data.wmap105C650) (verified V4.Data.wmap105C675)))))⟩
