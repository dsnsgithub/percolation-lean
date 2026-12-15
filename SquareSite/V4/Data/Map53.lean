import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr53 "wr53"
#table V4.Data.wy53 "wy53" 10
#kernel_true V4.Data.wmap53P : (full wr53 761287 750907).ok
#kernel_true V4.Data.wmap53C0 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 0 50
#kernel_true V4.Data.wmap53C50 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 50 50
#kernel_true V4.Data.wmap53C100 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 100 50
#kernel_true V4.Data.wmap53C150 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 150 50
#kernel_true V4.Data.wmap53C200 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 200 50
#kernel_true V4.Data.wmap53C250 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 250 50
#kernel_true V4.Data.wmap53C300 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 300 50
#kernel_true V4.Data.wmap53C350 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 350 50
#kernel_true V4.Data.wmap53C400 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 400 50
#kernel_true V4.Data.wmap53C450 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 450 50
#kernel_true V4.Data.wmap53C500 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 500 50
#kernel_true V4.Data.wmap53C550 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 550 50
#kernel_true V4.Data.wmap53C600 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 600 50
#kernel_true V4.Data.wmap53C650 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 650 25
#kernel_true V4.Data.wmap53C675 : batch (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 675 18
theorem V4.Data.wmap53 : Checked (full wr53 761287 750907) (atN hf) (project 750907 wf wy53 53) 693 := ⟨V4.Data.wmap53P,(join (join (join (verified V4.Data.wmap53C0) (join (verified V4.Data.wmap53C50) (verified V4.Data.wmap53C100))) (join (join (verified V4.Data.wmap53C150) (verified V4.Data.wmap53C200)) (join (verified V4.Data.wmap53C250) (verified V4.Data.wmap53C300)))) (join (join (join (verified V4.Data.wmap53C350) (verified V4.Data.wmap53C400)) (join (verified V4.Data.wmap53C450) (verified V4.Data.wmap53C500))) (join (join (verified V4.Data.wmap53C550) (verified V4.Data.wmap53C600)) (join (verified V4.Data.wmap53C650) (verified V4.Data.wmap53C675)))))⟩
