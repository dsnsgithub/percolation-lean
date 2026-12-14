import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr67 "wr67"
#table V4.Data.wy67 "wy67" 10
#kernel_true V4.Data.wmap67P : (full wr67 761287 750907).ok
#kernel_true V4.Data.wmap67C0 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 0 50
#kernel_true V4.Data.wmap67C50 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 50 50
#kernel_true V4.Data.wmap67C100 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 100 50
#kernel_true V4.Data.wmap67C150 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 150 50
#kernel_true V4.Data.wmap67C200 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 200 50
#kernel_true V4.Data.wmap67C250 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 250 50
#kernel_true V4.Data.wmap67C300 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 300 50
#kernel_true V4.Data.wmap67C350 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 350 50
#kernel_true V4.Data.wmap67C400 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 400 50
#kernel_true V4.Data.wmap67C450 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 450 50
#kernel_true V4.Data.wmap67C500 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 500 50
#kernel_true V4.Data.wmap67C550 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 550 50
#kernel_true V4.Data.wmap67C600 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 600 50
#kernel_true V4.Data.wmap67C650 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 650 25
#kernel_true V4.Data.wmap67C675 : batch (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 675 18
theorem V4.Data.wmap67 : Checked (full wr67 761287 750907) (atN hf) (project 750907 wf wy67 67) 693 := ⟨V4.Data.wmap67P,(join (join (join (verified V4.Data.wmap67C0) (join (verified V4.Data.wmap67C50) (verified V4.Data.wmap67C100))) (join (join (verified V4.Data.wmap67C150) (verified V4.Data.wmap67C200)) (join (verified V4.Data.wmap67C250) (verified V4.Data.wmap67C300)))) (join (join (join (verified V4.Data.wmap67C350) (verified V4.Data.wmap67C400)) (join (verified V4.Data.wmap67C450) (verified V4.Data.wmap67C500))) (join (join (verified V4.Data.wmap67C550) (verified V4.Data.wmap67C600)) (join (verified V4.Data.wmap67C650) (verified V4.Data.wmap67C675)))))⟩
