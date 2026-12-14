import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr71 "wr71"
#table V4.Data.wy71 "wy71" 10
#kernel_true V4.Data.wmap71P : (full wr71 761287 750907).ok
#kernel_true V4.Data.wmap71C0 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 0 50
#kernel_true V4.Data.wmap71C50 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 50 50
#kernel_true V4.Data.wmap71C100 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 100 50
#kernel_true V4.Data.wmap71C150 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 150 50
#kernel_true V4.Data.wmap71C200 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 200 50
#kernel_true V4.Data.wmap71C250 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 250 50
#kernel_true V4.Data.wmap71C300 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 300 50
#kernel_true V4.Data.wmap71C350 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 350 50
#kernel_true V4.Data.wmap71C400 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 400 50
#kernel_true V4.Data.wmap71C450 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 450 50
#kernel_true V4.Data.wmap71C500 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 500 50
#kernel_true V4.Data.wmap71C550 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 550 50
#kernel_true V4.Data.wmap71C600 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 600 50
#kernel_true V4.Data.wmap71C650 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 650 25
#kernel_true V4.Data.wmap71C675 : batch (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 675 18
theorem V4.Data.wmap71 : Checked (full wr71 761287 750907) (atN hf) (project 750907 wf wy71 71) 693 := ⟨V4.Data.wmap71P,(join (join (join (verified V4.Data.wmap71C0) (join (verified V4.Data.wmap71C50) (verified V4.Data.wmap71C100))) (join (join (verified V4.Data.wmap71C150) (verified V4.Data.wmap71C200)) (join (verified V4.Data.wmap71C250) (verified V4.Data.wmap71C300)))) (join (join (join (verified V4.Data.wmap71C350) (verified V4.Data.wmap71C400)) (join (verified V4.Data.wmap71C450) (verified V4.Data.wmap71C500))) (join (join (verified V4.Data.wmap71C550) (verified V4.Data.wmap71C600)) (join (verified V4.Data.wmap71C650) (verified V4.Data.wmap71C675)))))⟩
