import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr36 "wr36"
#table V4.Data.wy36 "wy36" 10
#kernel_true V4.Data.wmap36P : (full wr36 761287 750907).ok
#kernel_true V4.Data.wmap36C0 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 0 50
#kernel_true V4.Data.wmap36C50 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 50 50
#kernel_true V4.Data.wmap36C100 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 100 50
#kernel_true V4.Data.wmap36C150 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 150 50
#kernel_true V4.Data.wmap36C200 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 200 50
#kernel_true V4.Data.wmap36C250 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 250 50
#kernel_true V4.Data.wmap36C300 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 300 50
#kernel_true V4.Data.wmap36C350 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 350 50
#kernel_true V4.Data.wmap36C400 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 400 50
#kernel_true V4.Data.wmap36C450 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 450 50
#kernel_true V4.Data.wmap36C500 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 500 50
#kernel_true V4.Data.wmap36C550 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 550 50
#kernel_true V4.Data.wmap36C600 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 600 50
#kernel_true V4.Data.wmap36C650 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 650 25
#kernel_true V4.Data.wmap36C675 : batch (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 675 18
theorem V4.Data.wmap36 : Checked (full wr36 761287 750907) (atN hf) (project 750907 wf wy36 36) 693 := ⟨V4.Data.wmap36P,(join (join (join (verified V4.Data.wmap36C0) (join (verified V4.Data.wmap36C50) (verified V4.Data.wmap36C100))) (join (join (verified V4.Data.wmap36C150) (verified V4.Data.wmap36C200)) (join (verified V4.Data.wmap36C250) (verified V4.Data.wmap36C300)))) (join (join (join (verified V4.Data.wmap36C350) (verified V4.Data.wmap36C400)) (join (verified V4.Data.wmap36C450) (verified V4.Data.wmap36C500))) (join (join (verified V4.Data.wmap36C550) (verified V4.Data.wmap36C600)) (join (verified V4.Data.wmap36C650) (verified V4.Data.wmap36C675)))))⟩
