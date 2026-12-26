import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr18 "wr18"
#table V4.Data.wy18 "wy18" 10
#kernel_true V4.Data.wmap18P : (full wr18 761287 750907).ok
#kernel_true V4.Data.wmap18C0 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 0 50
#kernel_true V4.Data.wmap18C50 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 50 50
#kernel_true V4.Data.wmap18C100 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 100 50
#kernel_true V4.Data.wmap18C150 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 150 50
#kernel_true V4.Data.wmap18C200 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 200 50
#kernel_true V4.Data.wmap18C250 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 250 50
#kernel_true V4.Data.wmap18C300 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 300 50
#kernel_true V4.Data.wmap18C350 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 350 50
#kernel_true V4.Data.wmap18C400 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 400 50
#kernel_true V4.Data.wmap18C450 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 450 50
#kernel_true V4.Data.wmap18C500 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 500 50
#kernel_true V4.Data.wmap18C550 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 550 50
#kernel_true V4.Data.wmap18C600 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 600 50
#kernel_true V4.Data.wmap18C650 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 650 25
#kernel_true V4.Data.wmap18C675 : batch (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 675 18
theorem V4.Data.wmap18 : Checked (full wr18 761287 750907) (atN hf) (project 750907 wf wy18 18) 693 := ⟨V4.Data.wmap18P,(join (join (join (verified V4.Data.wmap18C0) (join (verified V4.Data.wmap18C50) (verified V4.Data.wmap18C100))) (join (join (verified V4.Data.wmap18C150) (verified V4.Data.wmap18C200)) (join (verified V4.Data.wmap18C250) (verified V4.Data.wmap18C300)))) (join (join (join (verified V4.Data.wmap18C350) (verified V4.Data.wmap18C400)) (join (verified V4.Data.wmap18C450) (verified V4.Data.wmap18C500))) (join (join (verified V4.Data.wmap18C550) (verified V4.Data.wmap18C600)) (join (verified V4.Data.wmap18C650) (verified V4.Data.wmap18C675)))))⟩
