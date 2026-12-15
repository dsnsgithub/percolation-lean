import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr85 "wr85"
#table V4.Data.wy85 "wy85" 10
#kernel_true V4.Data.wmap85P : (full wr85 761287 750907).ok
#kernel_true V4.Data.wmap85C0 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 0 50
#kernel_true V4.Data.wmap85C50 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 50 50
#kernel_true V4.Data.wmap85C100 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 100 50
#kernel_true V4.Data.wmap85C150 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 150 50
#kernel_true V4.Data.wmap85C200 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 200 50
#kernel_true V4.Data.wmap85C250 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 250 50
#kernel_true V4.Data.wmap85C300 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 300 50
#kernel_true V4.Data.wmap85C350 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 350 50
#kernel_true V4.Data.wmap85C400 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 400 50
#kernel_true V4.Data.wmap85C450 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 450 50
#kernel_true V4.Data.wmap85C500 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 500 50
#kernel_true V4.Data.wmap85C550 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 550 50
#kernel_true V4.Data.wmap85C600 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 600 50
#kernel_true V4.Data.wmap85C650 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 650 25
#kernel_true V4.Data.wmap85C675 : batch (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 675 18
theorem V4.Data.wmap85 : Checked (full wr85 761287 750907) (atN hf) (project 750907 wf wy85 85) 693 := ⟨V4.Data.wmap85P,(join (join (join (verified V4.Data.wmap85C0) (join (verified V4.Data.wmap85C50) (verified V4.Data.wmap85C100))) (join (join (verified V4.Data.wmap85C150) (verified V4.Data.wmap85C200)) (join (verified V4.Data.wmap85C250) (verified V4.Data.wmap85C300)))) (join (join (join (verified V4.Data.wmap85C350) (verified V4.Data.wmap85C400)) (join (verified V4.Data.wmap85C450) (verified V4.Data.wmap85C500))) (join (join (verified V4.Data.wmap85C550) (verified V4.Data.wmap85C600)) (join (verified V4.Data.wmap85C650) (verified V4.Data.wmap85C675)))))⟩
