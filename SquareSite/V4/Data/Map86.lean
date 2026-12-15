import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr86 "wr86"
#table V4.Data.wy86 "wy86" 10
#kernel_true V4.Data.wmap86P : (full wr86 761287 750907).ok
#kernel_true V4.Data.wmap86C0 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 0 50
#kernel_true V4.Data.wmap86C50 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 50 50
#kernel_true V4.Data.wmap86C100 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 100 50
#kernel_true V4.Data.wmap86C150 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 150 50
#kernel_true V4.Data.wmap86C200 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 200 50
#kernel_true V4.Data.wmap86C250 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 250 50
#kernel_true V4.Data.wmap86C300 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 300 50
#kernel_true V4.Data.wmap86C350 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 350 50
#kernel_true V4.Data.wmap86C400 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 400 50
#kernel_true V4.Data.wmap86C450 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 450 50
#kernel_true V4.Data.wmap86C500 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 500 50
#kernel_true V4.Data.wmap86C550 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 550 50
#kernel_true V4.Data.wmap86C600 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 600 50
#kernel_true V4.Data.wmap86C650 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 650 25
#kernel_true V4.Data.wmap86C675 : batch (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 675 18
theorem V4.Data.wmap86 : Checked (full wr86 761287 750907) (atN hf) (project 750907 wf wy86 86) 693 := ⟨V4.Data.wmap86P,(join (join (join (verified V4.Data.wmap86C0) (join (verified V4.Data.wmap86C50) (verified V4.Data.wmap86C100))) (join (join (verified V4.Data.wmap86C150) (verified V4.Data.wmap86C200)) (join (verified V4.Data.wmap86C250) (verified V4.Data.wmap86C300)))) (join (join (join (verified V4.Data.wmap86C350) (verified V4.Data.wmap86C400)) (join (verified V4.Data.wmap86C450) (verified V4.Data.wmap86C500))) (join (join (verified V4.Data.wmap86C550) (verified V4.Data.wmap86C600)) (join (verified V4.Data.wmap86C650) (verified V4.Data.wmap86C675)))))⟩
