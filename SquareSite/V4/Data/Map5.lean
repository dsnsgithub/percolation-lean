import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr5 "wr5"
#table V4.Data.wy5 "wy5" 10
#kernel_true V4.Data.wmap5P : (full wr5 761287 750907).ok
#kernel_true V4.Data.wmap5C0 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 0 50
#kernel_true V4.Data.wmap5C50 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 50 50
#kernel_true V4.Data.wmap5C100 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 100 50
#kernel_true V4.Data.wmap5C150 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 150 50
#kernel_true V4.Data.wmap5C200 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 200 50
#kernel_true V4.Data.wmap5C250 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 250 50
#kernel_true V4.Data.wmap5C300 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 300 50
#kernel_true V4.Data.wmap5C350 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 350 50
#kernel_true V4.Data.wmap5C400 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 400 50
#kernel_true V4.Data.wmap5C450 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 450 50
#kernel_true V4.Data.wmap5C500 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 500 50
#kernel_true V4.Data.wmap5C550 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 550 50
#kernel_true V4.Data.wmap5C600 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 600 50
#kernel_true V4.Data.wmap5C650 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 650 25
#kernel_true V4.Data.wmap5C675 : batch (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 675 18
theorem V4.Data.wmap5 : Checked (full wr5 761287 750907) (atN hf) (project 750907 wf wy5 5) 693 := ⟨V4.Data.wmap5P,(join (join (join (verified V4.Data.wmap5C0) (join (verified V4.Data.wmap5C50) (verified V4.Data.wmap5C100))) (join (join (verified V4.Data.wmap5C150) (verified V4.Data.wmap5C200)) (join (verified V4.Data.wmap5C250) (verified V4.Data.wmap5C300)))) (join (join (join (verified V4.Data.wmap5C350) (verified V4.Data.wmap5C400)) (join (verified V4.Data.wmap5C450) (verified V4.Data.wmap5C500))) (join (join (verified V4.Data.wmap5C550) (verified V4.Data.wmap5C600)) (join (verified V4.Data.wmap5C650) (verified V4.Data.wmap5C675)))))⟩
