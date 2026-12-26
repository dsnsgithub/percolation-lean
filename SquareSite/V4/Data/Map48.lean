import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr48 "wr48"
#table V4.Data.wy48 "wy48" 10
#kernel_true V4.Data.wmap48P : (full wr48 761287 750907).ok
#kernel_true V4.Data.wmap48C0 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 0 50
#kernel_true V4.Data.wmap48C50 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 50 50
#kernel_true V4.Data.wmap48C100 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 100 50
#kernel_true V4.Data.wmap48C150 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 150 50
#kernel_true V4.Data.wmap48C200 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 200 50
#kernel_true V4.Data.wmap48C250 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 250 50
#kernel_true V4.Data.wmap48C300 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 300 50
#kernel_true V4.Data.wmap48C350 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 350 50
#kernel_true V4.Data.wmap48C400 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 400 50
#kernel_true V4.Data.wmap48C450 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 450 50
#kernel_true V4.Data.wmap48C500 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 500 50
#kernel_true V4.Data.wmap48C550 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 550 50
#kernel_true V4.Data.wmap48C600 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 600 50
#kernel_true V4.Data.wmap48C650 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 650 25
#kernel_true V4.Data.wmap48C675 : batch (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 675 18
theorem V4.Data.wmap48 : Checked (full wr48 761287 750907) (atN hf) (project 750907 wf wy48 48) 693 := ⟨V4.Data.wmap48P,(join (join (join (verified V4.Data.wmap48C0) (join (verified V4.Data.wmap48C50) (verified V4.Data.wmap48C100))) (join (join (verified V4.Data.wmap48C150) (verified V4.Data.wmap48C200)) (join (verified V4.Data.wmap48C250) (verified V4.Data.wmap48C300)))) (join (join (join (verified V4.Data.wmap48C350) (verified V4.Data.wmap48C400)) (join (verified V4.Data.wmap48C450) (verified V4.Data.wmap48C500))) (join (join (verified V4.Data.wmap48C550) (verified V4.Data.wmap48C600)) (join (verified V4.Data.wmap48C650) (verified V4.Data.wmap48C675)))))⟩
