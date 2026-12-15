import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr101 "wr101"
#table V4.Data.wy101 "wy101" 10
#kernel_true V4.Data.wmap101P : (full wr101 761287 750907).ok
#kernel_true V4.Data.wmap101C0 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 0 50
#kernel_true V4.Data.wmap101C50 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 50 50
#kernel_true V4.Data.wmap101C100 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 100 50
#kernel_true V4.Data.wmap101C150 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 150 50
#kernel_true V4.Data.wmap101C200 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 200 50
#kernel_true V4.Data.wmap101C250 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 250 50
#kernel_true V4.Data.wmap101C300 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 300 50
#kernel_true V4.Data.wmap101C350 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 350 50
#kernel_true V4.Data.wmap101C400 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 400 50
#kernel_true V4.Data.wmap101C450 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 450 50
#kernel_true V4.Data.wmap101C500 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 500 50
#kernel_true V4.Data.wmap101C550 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 550 50
#kernel_true V4.Data.wmap101C600 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 600 50
#kernel_true V4.Data.wmap101C650 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 650 25
#kernel_true V4.Data.wmap101C675 : batch (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 675 18
theorem V4.Data.wmap101 : Checked (full wr101 761287 750907) (atN hf) (project 750907 wf wy101 101) 693 := ⟨V4.Data.wmap101P,(join (join (join (verified V4.Data.wmap101C0) (join (verified V4.Data.wmap101C50) (verified V4.Data.wmap101C100))) (join (join (verified V4.Data.wmap101C150) (verified V4.Data.wmap101C200)) (join (verified V4.Data.wmap101C250) (verified V4.Data.wmap101C300)))) (join (join (join (verified V4.Data.wmap101C350) (verified V4.Data.wmap101C400)) (join (verified V4.Data.wmap101C450) (verified V4.Data.wmap101C500))) (join (join (verified V4.Data.wmap101C550) (verified V4.Data.wmap101C600)) (join (verified V4.Data.wmap101C650) (verified V4.Data.wmap101C675)))))⟩
