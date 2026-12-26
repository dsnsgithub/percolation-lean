import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr118 "wr118"
#table V4.Data.wy118 "wy118" 10
#kernel_true V4.Data.wmap118P : (full wr118 761287 750907).ok
#kernel_true V4.Data.wmap118C0 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 0 50
#kernel_true V4.Data.wmap118C50 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 50 50
#kernel_true V4.Data.wmap118C100 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 100 50
#kernel_true V4.Data.wmap118C150 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 150 50
#kernel_true V4.Data.wmap118C200 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 200 50
#kernel_true V4.Data.wmap118C250 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 250 50
#kernel_true V4.Data.wmap118C300 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 300 50
#kernel_true V4.Data.wmap118C350 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 350 50
#kernel_true V4.Data.wmap118C400 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 400 50
#kernel_true V4.Data.wmap118C450 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 450 50
#kernel_true V4.Data.wmap118C500 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 500 50
#kernel_true V4.Data.wmap118C550 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 550 50
#kernel_true V4.Data.wmap118C600 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 600 50
#kernel_true V4.Data.wmap118C650 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 650 25
#kernel_true V4.Data.wmap118C675 : batch (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 675 18
theorem V4.Data.wmap118 : Checked (full wr118 761287 750907) (atN hf) (project 750907 wf wy118 118) 693 := ⟨V4.Data.wmap118P,(join (join (join (verified V4.Data.wmap118C0) (join (verified V4.Data.wmap118C50) (verified V4.Data.wmap118C100))) (join (join (verified V4.Data.wmap118C150) (verified V4.Data.wmap118C200)) (join (verified V4.Data.wmap118C250) (verified V4.Data.wmap118C300)))) (join (join (join (verified V4.Data.wmap118C350) (verified V4.Data.wmap118C400)) (join (verified V4.Data.wmap118C450) (verified V4.Data.wmap118C500))) (join (join (verified V4.Data.wmap118C550) (verified V4.Data.wmap118C600)) (join (verified V4.Data.wmap118C650) (verified V4.Data.wmap118C675)))))⟩
