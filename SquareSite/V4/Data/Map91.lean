import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr91 "wr91"
#table V4.Data.wy91 "wy91" 10
#kernel_true V4.Data.wmap91P : (full wr91 761287 750907).ok
#kernel_true V4.Data.wmap91C0 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 0 50
#kernel_true V4.Data.wmap91C50 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 50 50
#kernel_true V4.Data.wmap91C100 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 100 50
#kernel_true V4.Data.wmap91C150 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 150 50
#kernel_true V4.Data.wmap91C200 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 200 50
#kernel_true V4.Data.wmap91C250 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 250 50
#kernel_true V4.Data.wmap91C300 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 300 50
#kernel_true V4.Data.wmap91C350 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 350 50
#kernel_true V4.Data.wmap91C400 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 400 50
#kernel_true V4.Data.wmap91C450 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 450 50
#kernel_true V4.Data.wmap91C500 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 500 50
#kernel_true V4.Data.wmap91C550 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 550 50
#kernel_true V4.Data.wmap91C600 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 600 50
#kernel_true V4.Data.wmap91C650 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 650 25
#kernel_true V4.Data.wmap91C675 : batch (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 675 18
theorem V4.Data.wmap91 : Checked (full wr91 761287 750907) (atN hf) (project 750907 wf wy91 91) 693 := ⟨V4.Data.wmap91P,(join (join (join (verified V4.Data.wmap91C0) (join (verified V4.Data.wmap91C50) (verified V4.Data.wmap91C100))) (join (join (verified V4.Data.wmap91C150) (verified V4.Data.wmap91C200)) (join (verified V4.Data.wmap91C250) (verified V4.Data.wmap91C300)))) (join (join (join (verified V4.Data.wmap91C350) (verified V4.Data.wmap91C400)) (join (verified V4.Data.wmap91C450) (verified V4.Data.wmap91C500))) (join (join (verified V4.Data.wmap91C550) (verified V4.Data.wmap91C600)) (join (verified V4.Data.wmap91C650) (verified V4.Data.wmap91C675)))))⟩
