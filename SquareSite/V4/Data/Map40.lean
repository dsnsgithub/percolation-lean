import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr40 "wr40"
#table V4.Data.wy40 "wy40" 10
#kernel_true V4.Data.wmap40P : (full wr40 761287 750907).ok
#kernel_true V4.Data.wmap40C0 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 0 50
#kernel_true V4.Data.wmap40C50 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 50 50
#kernel_true V4.Data.wmap40C100 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 100 50
#kernel_true V4.Data.wmap40C150 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 150 50
#kernel_true V4.Data.wmap40C200 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 200 50
#kernel_true V4.Data.wmap40C250 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 250 50
#kernel_true V4.Data.wmap40C300 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 300 50
#kernel_true V4.Data.wmap40C350 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 350 50
#kernel_true V4.Data.wmap40C400 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 400 50
#kernel_true V4.Data.wmap40C450 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 450 50
#kernel_true V4.Data.wmap40C500 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 500 50
#kernel_true V4.Data.wmap40C550 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 550 50
#kernel_true V4.Data.wmap40C600 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 600 50
#kernel_true V4.Data.wmap40C650 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 650 25
#kernel_true V4.Data.wmap40C675 : batch (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 675 18
theorem V4.Data.wmap40 : Checked (full wr40 761287 750907) (atN hf) (project 750907 wf wy40 40) 693 := ⟨V4.Data.wmap40P,(join (join (join (verified V4.Data.wmap40C0) (join (verified V4.Data.wmap40C50) (verified V4.Data.wmap40C100))) (join (join (verified V4.Data.wmap40C150) (verified V4.Data.wmap40C200)) (join (verified V4.Data.wmap40C250) (verified V4.Data.wmap40C300)))) (join (join (join (verified V4.Data.wmap40C350) (verified V4.Data.wmap40C400)) (join (verified V4.Data.wmap40C450) (verified V4.Data.wmap40C500))) (join (join (verified V4.Data.wmap40C550) (verified V4.Data.wmap40C600)) (join (verified V4.Data.wmap40C650) (verified V4.Data.wmap40C675)))))⟩
