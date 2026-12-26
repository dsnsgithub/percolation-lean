import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr102 "wr102"
#table V4.Data.wy102 "wy102" 10
#kernel_true V4.Data.wmap102P : (full wr102 761287 750907).ok
#kernel_true V4.Data.wmap102C0 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 0 50
#kernel_true V4.Data.wmap102C50 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 50 50
#kernel_true V4.Data.wmap102C100 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 100 50
#kernel_true V4.Data.wmap102C150 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 150 50
#kernel_true V4.Data.wmap102C200 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 200 50
#kernel_true V4.Data.wmap102C250 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 250 50
#kernel_true V4.Data.wmap102C300 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 300 50
#kernel_true V4.Data.wmap102C350 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 350 50
#kernel_true V4.Data.wmap102C400 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 400 50
#kernel_true V4.Data.wmap102C450 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 450 50
#kernel_true V4.Data.wmap102C500 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 500 50
#kernel_true V4.Data.wmap102C550 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 550 50
#kernel_true V4.Data.wmap102C600 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 600 50
#kernel_true V4.Data.wmap102C650 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 650 25
#kernel_true V4.Data.wmap102C675 : batch (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 675 18
theorem V4.Data.wmap102 : Checked (full wr102 761287 750907) (atN hf) (project 750907 wf wy102 102) 693 := ⟨V4.Data.wmap102P,(join (join (join (verified V4.Data.wmap102C0) (join (verified V4.Data.wmap102C50) (verified V4.Data.wmap102C100))) (join (join (verified V4.Data.wmap102C150) (verified V4.Data.wmap102C200)) (join (verified V4.Data.wmap102C250) (verified V4.Data.wmap102C300)))) (join (join (join (verified V4.Data.wmap102C350) (verified V4.Data.wmap102C400)) (join (verified V4.Data.wmap102C450) (verified V4.Data.wmap102C500))) (join (join (verified V4.Data.wmap102C550) (verified V4.Data.wmap102C600)) (join (verified V4.Data.wmap102C650) (verified V4.Data.wmap102C675)))))⟩
