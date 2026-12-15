import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr108 "wr108"
#table V4.Data.wy108 "wy108" 10
#kernel_true V4.Data.wmap108P : (full wr108 761287 750907).ok
#kernel_true V4.Data.wmap108C0 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 0 50
#kernel_true V4.Data.wmap108C50 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 50 50
#kernel_true V4.Data.wmap108C100 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 100 50
#kernel_true V4.Data.wmap108C150 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 150 50
#kernel_true V4.Data.wmap108C200 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 200 50
#kernel_true V4.Data.wmap108C250 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 250 50
#kernel_true V4.Data.wmap108C300 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 300 50
#kernel_true V4.Data.wmap108C350 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 350 50
#kernel_true V4.Data.wmap108C400 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 400 50
#kernel_true V4.Data.wmap108C450 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 450 50
#kernel_true V4.Data.wmap108C500 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 500 50
#kernel_true V4.Data.wmap108C550 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 550 50
#kernel_true V4.Data.wmap108C600 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 600 50
#kernel_true V4.Data.wmap108C650 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 650 25
#kernel_true V4.Data.wmap108C675 : batch (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 675 18
theorem V4.Data.wmap108 : Checked (full wr108 761287 750907) (atN hf) (project 750907 wf wy108 108) 693 := ⟨V4.Data.wmap108P,(join (join (join (verified V4.Data.wmap108C0) (join (verified V4.Data.wmap108C50) (verified V4.Data.wmap108C100))) (join (join (verified V4.Data.wmap108C150) (verified V4.Data.wmap108C200)) (join (verified V4.Data.wmap108C250) (verified V4.Data.wmap108C300)))) (join (join (join (verified V4.Data.wmap108C350) (verified V4.Data.wmap108C400)) (join (verified V4.Data.wmap108C450) (verified V4.Data.wmap108C500))) (join (join (verified V4.Data.wmap108C550) (verified V4.Data.wmap108C600)) (join (verified V4.Data.wmap108C650) (verified V4.Data.wmap108C675)))))⟩
