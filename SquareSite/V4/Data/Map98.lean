import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr98 "wr98"
#table V4.Data.wy98 "wy98" 10
#kernel_true V4.Data.wmap98P : (full wr98 761287 750907).ok
#kernel_true V4.Data.wmap98C0 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 0 50
#kernel_true V4.Data.wmap98C50 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 50 50
#kernel_true V4.Data.wmap98C100 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 100 50
#kernel_true V4.Data.wmap98C150 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 150 50
#kernel_true V4.Data.wmap98C200 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 200 50
#kernel_true V4.Data.wmap98C250 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 250 50
#kernel_true V4.Data.wmap98C300 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 300 50
#kernel_true V4.Data.wmap98C350 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 350 50
#kernel_true V4.Data.wmap98C400 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 400 50
#kernel_true V4.Data.wmap98C450 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 450 50
#kernel_true V4.Data.wmap98C500 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 500 50
#kernel_true V4.Data.wmap98C550 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 550 50
#kernel_true V4.Data.wmap98C600 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 600 50
#kernel_true V4.Data.wmap98C650 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 650 25
#kernel_true V4.Data.wmap98C675 : batch (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 675 18
theorem V4.Data.wmap98 : Checked (full wr98 761287 750907) (atN hf) (project 750907 wf wy98 98) 693 := ⟨V4.Data.wmap98P,(join (join (join (verified V4.Data.wmap98C0) (join (verified V4.Data.wmap98C50) (verified V4.Data.wmap98C100))) (join (join (verified V4.Data.wmap98C150) (verified V4.Data.wmap98C200)) (join (verified V4.Data.wmap98C250) (verified V4.Data.wmap98C300)))) (join (join (join (verified V4.Data.wmap98C350) (verified V4.Data.wmap98C400)) (join (verified V4.Data.wmap98C450) (verified V4.Data.wmap98C500))) (join (join (verified V4.Data.wmap98C550) (verified V4.Data.wmap98C600)) (join (verified V4.Data.wmap98C650) (verified V4.Data.wmap98C675)))))⟩
