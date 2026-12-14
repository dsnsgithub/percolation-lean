import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr38 "wr38"
#table V4.Data.wy38 "wy38" 10
#kernel_true V4.Data.wmap38P : (full wr38 761287 750907).ok
#kernel_true V4.Data.wmap38C0 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 0 50
#kernel_true V4.Data.wmap38C50 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 50 50
#kernel_true V4.Data.wmap38C100 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 100 50
#kernel_true V4.Data.wmap38C150 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 150 50
#kernel_true V4.Data.wmap38C200 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 200 50
#kernel_true V4.Data.wmap38C250 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 250 50
#kernel_true V4.Data.wmap38C300 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 300 50
#kernel_true V4.Data.wmap38C350 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 350 50
#kernel_true V4.Data.wmap38C400 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 400 50
#kernel_true V4.Data.wmap38C450 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 450 50
#kernel_true V4.Data.wmap38C500 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 500 50
#kernel_true V4.Data.wmap38C550 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 550 50
#kernel_true V4.Data.wmap38C600 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 600 50
#kernel_true V4.Data.wmap38C650 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 650 25
#kernel_true V4.Data.wmap38C675 : batch (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 675 18
theorem V4.Data.wmap38 : Checked (full wr38 761287 750907) (atN hf) (project 750907 wf wy38 38) 693 := ⟨V4.Data.wmap38P,(join (join (join (verified V4.Data.wmap38C0) (join (verified V4.Data.wmap38C50) (verified V4.Data.wmap38C100))) (join (join (verified V4.Data.wmap38C150) (verified V4.Data.wmap38C200)) (join (verified V4.Data.wmap38C250) (verified V4.Data.wmap38C300)))) (join (join (join (verified V4.Data.wmap38C350) (verified V4.Data.wmap38C400)) (join (verified V4.Data.wmap38C450) (verified V4.Data.wmap38C500))) (join (join (verified V4.Data.wmap38C550) (verified V4.Data.wmap38C600)) (join (verified V4.Data.wmap38C650) (verified V4.Data.wmap38C675)))))⟩
