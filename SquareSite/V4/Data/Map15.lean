import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr15 "wr15"
#table V4.Data.wy15 "wy15" 10
#kernel_true V4.Data.wmap15P : (full wr15 761287 750907).ok
#kernel_true V4.Data.wmap15C0 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 0 50
#kernel_true V4.Data.wmap15C50 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 50 50
#kernel_true V4.Data.wmap15C100 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 100 50
#kernel_true V4.Data.wmap15C150 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 150 50
#kernel_true V4.Data.wmap15C200 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 200 50
#kernel_true V4.Data.wmap15C250 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 250 50
#kernel_true V4.Data.wmap15C300 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 300 50
#kernel_true V4.Data.wmap15C350 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 350 50
#kernel_true V4.Data.wmap15C400 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 400 50
#kernel_true V4.Data.wmap15C450 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 450 50
#kernel_true V4.Data.wmap15C500 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 500 50
#kernel_true V4.Data.wmap15C550 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 550 50
#kernel_true V4.Data.wmap15C600 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 600 50
#kernel_true V4.Data.wmap15C650 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 650 25
#kernel_true V4.Data.wmap15C675 : batch (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 675 18
theorem V4.Data.wmap15 : Checked (full wr15 761287 750907) (atN hf) (project 750907 wf wy15 15) 693 := ⟨V4.Data.wmap15P,(join (join (join (verified V4.Data.wmap15C0) (join (verified V4.Data.wmap15C50) (verified V4.Data.wmap15C100))) (join (join (verified V4.Data.wmap15C150) (verified V4.Data.wmap15C200)) (join (verified V4.Data.wmap15C250) (verified V4.Data.wmap15C300)))) (join (join (join (verified V4.Data.wmap15C350) (verified V4.Data.wmap15C400)) (join (verified V4.Data.wmap15C450) (verified V4.Data.wmap15C500))) (join (join (verified V4.Data.wmap15C550) (verified V4.Data.wmap15C600)) (join (verified V4.Data.wmap15C650) (verified V4.Data.wmap15C675)))))⟩
