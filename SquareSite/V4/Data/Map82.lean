import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr82 "wr82"
#table V4.Data.wy82 "wy82" 10
#kernel_true V4.Data.wmap82P : (full wr82 761287 750907).ok
#kernel_true V4.Data.wmap82C0 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 0 50
#kernel_true V4.Data.wmap82C50 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 50 50
#kernel_true V4.Data.wmap82C100 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 100 50
#kernel_true V4.Data.wmap82C150 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 150 50
#kernel_true V4.Data.wmap82C200 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 200 50
#kernel_true V4.Data.wmap82C250 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 250 50
#kernel_true V4.Data.wmap82C300 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 300 50
#kernel_true V4.Data.wmap82C350 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 350 50
#kernel_true V4.Data.wmap82C400 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 400 50
#kernel_true V4.Data.wmap82C450 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 450 50
#kernel_true V4.Data.wmap82C500 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 500 50
#kernel_true V4.Data.wmap82C550 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 550 50
#kernel_true V4.Data.wmap82C600 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 600 50
#kernel_true V4.Data.wmap82C650 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 650 25
#kernel_true V4.Data.wmap82C675 : batch (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 675 18
theorem V4.Data.wmap82 : Checked (full wr82 761287 750907) (atN hf) (project 750907 wf wy82 82) 693 := ⟨V4.Data.wmap82P,(join (join (join (verified V4.Data.wmap82C0) (join (verified V4.Data.wmap82C50) (verified V4.Data.wmap82C100))) (join (join (verified V4.Data.wmap82C150) (verified V4.Data.wmap82C200)) (join (verified V4.Data.wmap82C250) (verified V4.Data.wmap82C300)))) (join (join (join (verified V4.Data.wmap82C350) (verified V4.Data.wmap82C400)) (join (verified V4.Data.wmap82C450) (verified V4.Data.wmap82C500))) (join (join (verified V4.Data.wmap82C550) (verified V4.Data.wmap82C600)) (join (verified V4.Data.wmap82C650) (verified V4.Data.wmap82C675)))))⟩
