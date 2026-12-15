import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr14 "wr14"
#table V4.Data.wy14 "wy14" 10
#kernel_true V4.Data.wmap14P : (full wr14 761287 750907).ok
#kernel_true V4.Data.wmap14C0 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 0 50
#kernel_true V4.Data.wmap14C50 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 50 50
#kernel_true V4.Data.wmap14C100 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 100 50
#kernel_true V4.Data.wmap14C150 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 150 50
#kernel_true V4.Data.wmap14C200 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 200 50
#kernel_true V4.Data.wmap14C250 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 250 50
#kernel_true V4.Data.wmap14C300 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 300 50
#kernel_true V4.Data.wmap14C350 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 350 50
#kernel_true V4.Data.wmap14C400 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 400 50
#kernel_true V4.Data.wmap14C450 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 450 50
#kernel_true V4.Data.wmap14C500 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 500 50
#kernel_true V4.Data.wmap14C550 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 550 50
#kernel_true V4.Data.wmap14C600 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 600 50
#kernel_true V4.Data.wmap14C650 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 650 25
#kernel_true V4.Data.wmap14C675 : batch (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 675 18
theorem V4.Data.wmap14 : Checked (full wr14 761287 750907) (atN hf) (project 750907 wf wy14 14) 693 := ⟨V4.Data.wmap14P,(join (join (join (verified V4.Data.wmap14C0) (join (verified V4.Data.wmap14C50) (verified V4.Data.wmap14C100))) (join (join (verified V4.Data.wmap14C150) (verified V4.Data.wmap14C200)) (join (verified V4.Data.wmap14C250) (verified V4.Data.wmap14C300)))) (join (join (join (verified V4.Data.wmap14C350) (verified V4.Data.wmap14C400)) (join (verified V4.Data.wmap14C450) (verified V4.Data.wmap14C500))) (join (join (verified V4.Data.wmap14C550) (verified V4.Data.wmap14C600)) (join (verified V4.Data.wmap14C650) (verified V4.Data.wmap14C675)))))⟩
