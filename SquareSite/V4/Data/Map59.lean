import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr59 "wr59"
#table V4.Data.wy59 "wy59" 10
#kernel_true V4.Data.wmap59P : (full wr59 761287 750907).ok
#kernel_true V4.Data.wmap59C0 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 0 50
#kernel_true V4.Data.wmap59C50 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 50 50
#kernel_true V4.Data.wmap59C100 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 100 50
#kernel_true V4.Data.wmap59C150 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 150 50
#kernel_true V4.Data.wmap59C200 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 200 50
#kernel_true V4.Data.wmap59C250 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 250 50
#kernel_true V4.Data.wmap59C300 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 300 50
#kernel_true V4.Data.wmap59C350 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 350 50
#kernel_true V4.Data.wmap59C400 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 400 50
#kernel_true V4.Data.wmap59C450 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 450 50
#kernel_true V4.Data.wmap59C500 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 500 50
#kernel_true V4.Data.wmap59C550 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 550 50
#kernel_true V4.Data.wmap59C600 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 600 50
#kernel_true V4.Data.wmap59C650 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 650 25
#kernel_true V4.Data.wmap59C675 : batch (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 675 18
theorem V4.Data.wmap59 : Checked (full wr59 761287 750907) (atN hf) (project 750907 wf wy59 59) 693 := ⟨V4.Data.wmap59P,(join (join (join (verified V4.Data.wmap59C0) (join (verified V4.Data.wmap59C50) (verified V4.Data.wmap59C100))) (join (join (verified V4.Data.wmap59C150) (verified V4.Data.wmap59C200)) (join (verified V4.Data.wmap59C250) (verified V4.Data.wmap59C300)))) (join (join (join (verified V4.Data.wmap59C350) (verified V4.Data.wmap59C400)) (join (verified V4.Data.wmap59C450) (verified V4.Data.wmap59C500))) (join (join (verified V4.Data.wmap59C550) (verified V4.Data.wmap59C600)) (join (verified V4.Data.wmap59C650) (verified V4.Data.wmap59C675)))))⟩
