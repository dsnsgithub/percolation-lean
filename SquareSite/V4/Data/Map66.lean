import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr66 "wr66"
#table V4.Data.wy66 "wy66" 10
#kernel_true V4.Data.wmap66P : (full wr66 761287 750907).ok
#kernel_true V4.Data.wmap66C0 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 0 50
#kernel_true V4.Data.wmap66C50 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 50 50
#kernel_true V4.Data.wmap66C100 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 100 50
#kernel_true V4.Data.wmap66C150 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 150 50
#kernel_true V4.Data.wmap66C200 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 200 50
#kernel_true V4.Data.wmap66C250 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 250 50
#kernel_true V4.Data.wmap66C300 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 300 50
#kernel_true V4.Data.wmap66C350 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 350 50
#kernel_true V4.Data.wmap66C400 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 400 50
#kernel_true V4.Data.wmap66C450 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 450 50
#kernel_true V4.Data.wmap66C500 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 500 50
#kernel_true V4.Data.wmap66C550 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 550 50
#kernel_true V4.Data.wmap66C600 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 600 50
#kernel_true V4.Data.wmap66C650 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 650 25
#kernel_true V4.Data.wmap66C675 : batch (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 675 18
theorem V4.Data.wmap66 : Checked (full wr66 761287 750907) (atN hf) (project 750907 wf wy66 66) 693 := ⟨V4.Data.wmap66P,(join (join (join (verified V4.Data.wmap66C0) (join (verified V4.Data.wmap66C50) (verified V4.Data.wmap66C100))) (join (join (verified V4.Data.wmap66C150) (verified V4.Data.wmap66C200)) (join (verified V4.Data.wmap66C250) (verified V4.Data.wmap66C300)))) (join (join (join (verified V4.Data.wmap66C350) (verified V4.Data.wmap66C400)) (join (verified V4.Data.wmap66C450) (verified V4.Data.wmap66C500))) (join (join (verified V4.Data.wmap66C550) (verified V4.Data.wmap66C600)) (join (verified V4.Data.wmap66C650) (verified V4.Data.wmap66C675)))))⟩
