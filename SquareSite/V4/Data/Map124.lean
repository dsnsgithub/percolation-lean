import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr124 "wr124"
#table V4.Data.wy124 "wy124" 10
#kernel_true V4.Data.wmap124P : (full wr124 761287 750907).ok
#kernel_true V4.Data.wmap124C0 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 0 50
#kernel_true V4.Data.wmap124C50 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 50 50
#kernel_true V4.Data.wmap124C100 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 100 50
#kernel_true V4.Data.wmap124C150 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 150 50
#kernel_true V4.Data.wmap124C200 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 200 50
#kernel_true V4.Data.wmap124C250 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 250 50
#kernel_true V4.Data.wmap124C300 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 300 50
#kernel_true V4.Data.wmap124C350 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 350 50
#kernel_true V4.Data.wmap124C400 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 400 50
#kernel_true V4.Data.wmap124C450 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 450 50
#kernel_true V4.Data.wmap124C500 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 500 50
#kernel_true V4.Data.wmap124C550 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 550 50
#kernel_true V4.Data.wmap124C600 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 600 50
#kernel_true V4.Data.wmap124C650 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 650 25
#kernel_true V4.Data.wmap124C675 : batch (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 675 18
theorem V4.Data.wmap124 : Checked (full wr124 761287 750907) (atN hf) (project 750907 wf wy124 124) 693 := ⟨V4.Data.wmap124P,(join (join (join (verified V4.Data.wmap124C0) (join (verified V4.Data.wmap124C50) (verified V4.Data.wmap124C100))) (join (join (verified V4.Data.wmap124C150) (verified V4.Data.wmap124C200)) (join (verified V4.Data.wmap124C250) (verified V4.Data.wmap124C300)))) (join (join (join (verified V4.Data.wmap124C350) (verified V4.Data.wmap124C400)) (join (verified V4.Data.wmap124C450) (verified V4.Data.wmap124C500))) (join (join (verified V4.Data.wmap124C550) (verified V4.Data.wmap124C600)) (join (verified V4.Data.wmap124C650) (verified V4.Data.wmap124C675)))))⟩
