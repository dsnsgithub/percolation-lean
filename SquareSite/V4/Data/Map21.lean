import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr21 "wr21"
#table V4.Data.wy21 "wy21" 10
#kernel_true V4.Data.wmap21P : (full wr21 761287 750907).ok
#kernel_true V4.Data.wmap21C0 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 0 50
#kernel_true V4.Data.wmap21C50 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 50 50
#kernel_true V4.Data.wmap21C100 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 100 50
#kernel_true V4.Data.wmap21C150 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 150 50
#kernel_true V4.Data.wmap21C200 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 200 50
#kernel_true V4.Data.wmap21C250 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 250 50
#kernel_true V4.Data.wmap21C300 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 300 50
#kernel_true V4.Data.wmap21C350 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 350 50
#kernel_true V4.Data.wmap21C400 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 400 50
#kernel_true V4.Data.wmap21C450 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 450 50
#kernel_true V4.Data.wmap21C500 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 500 50
#kernel_true V4.Data.wmap21C550 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 550 50
#kernel_true V4.Data.wmap21C600 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 600 50
#kernel_true V4.Data.wmap21C650 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 650 25
#kernel_true V4.Data.wmap21C675 : batch (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 675 18
theorem V4.Data.wmap21 : Checked (full wr21 761287 750907) (atN hf) (project 750907 wf wy21 21) 693 := ⟨V4.Data.wmap21P,(join (join (join (verified V4.Data.wmap21C0) (join (verified V4.Data.wmap21C50) (verified V4.Data.wmap21C100))) (join (join (verified V4.Data.wmap21C150) (verified V4.Data.wmap21C200)) (join (verified V4.Data.wmap21C250) (verified V4.Data.wmap21C300)))) (join (join (join (verified V4.Data.wmap21C350) (verified V4.Data.wmap21C400)) (join (verified V4.Data.wmap21C450) (verified V4.Data.wmap21C500))) (join (join (verified V4.Data.wmap21C550) (verified V4.Data.wmap21C600)) (join (verified V4.Data.wmap21C650) (verified V4.Data.wmap21C675)))))⟩
