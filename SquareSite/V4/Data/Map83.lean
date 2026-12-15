import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr83 "wr83"
#table V4.Data.wy83 "wy83" 10
#kernel_true V4.Data.wmap83P : (full wr83 761287 750907).ok
#kernel_true V4.Data.wmap83C0 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 0 50
#kernel_true V4.Data.wmap83C50 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 50 50
#kernel_true V4.Data.wmap83C100 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 100 50
#kernel_true V4.Data.wmap83C150 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 150 50
#kernel_true V4.Data.wmap83C200 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 200 50
#kernel_true V4.Data.wmap83C250 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 250 50
#kernel_true V4.Data.wmap83C300 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 300 50
#kernel_true V4.Data.wmap83C350 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 350 50
#kernel_true V4.Data.wmap83C400 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 400 50
#kernel_true V4.Data.wmap83C450 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 450 50
#kernel_true V4.Data.wmap83C500 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 500 50
#kernel_true V4.Data.wmap83C550 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 550 50
#kernel_true V4.Data.wmap83C600 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 600 50
#kernel_true V4.Data.wmap83C650 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 650 25
#kernel_true V4.Data.wmap83C675 : batch (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 675 18
theorem V4.Data.wmap83 : Checked (full wr83 761287 750907) (atN hf) (project 750907 wf wy83 83) 693 := ⟨V4.Data.wmap83P,(join (join (join (verified V4.Data.wmap83C0) (join (verified V4.Data.wmap83C50) (verified V4.Data.wmap83C100))) (join (join (verified V4.Data.wmap83C150) (verified V4.Data.wmap83C200)) (join (verified V4.Data.wmap83C250) (verified V4.Data.wmap83C300)))) (join (join (join (verified V4.Data.wmap83C350) (verified V4.Data.wmap83C400)) (join (verified V4.Data.wmap83C450) (verified V4.Data.wmap83C500))) (join (join (verified V4.Data.wmap83C550) (verified V4.Data.wmap83C600)) (join (verified V4.Data.wmap83C650) (verified V4.Data.wmap83C675)))))⟩
