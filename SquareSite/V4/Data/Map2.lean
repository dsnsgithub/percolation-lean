import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr2 "wr2"
#table V4.Data.wy2 "wy2" 10
#kernel_true V4.Data.wmap2P : (full wr2 761287 750907).ok
#kernel_true V4.Data.wmap2C0 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 0 50
#kernel_true V4.Data.wmap2C50 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 50 50
#kernel_true V4.Data.wmap2C100 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 100 50
#kernel_true V4.Data.wmap2C150 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 150 50
#kernel_true V4.Data.wmap2C200 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 200 50
#kernel_true V4.Data.wmap2C250 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 250 50
#kernel_true V4.Data.wmap2C300 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 300 50
#kernel_true V4.Data.wmap2C350 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 350 50
#kernel_true V4.Data.wmap2C400 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 400 50
#kernel_true V4.Data.wmap2C450 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 450 50
#kernel_true V4.Data.wmap2C500 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 500 50
#kernel_true V4.Data.wmap2C550 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 550 50
#kernel_true V4.Data.wmap2C600 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 600 50
#kernel_true V4.Data.wmap2C650 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 650 25
#kernel_true V4.Data.wmap2C675 : batch (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 675 18
theorem V4.Data.wmap2 : Checked (full wr2 761287 750907) (atN hf) (project 750907 wf wy2 2) 693 := ⟨V4.Data.wmap2P,(join (join (join (verified V4.Data.wmap2C0) (join (verified V4.Data.wmap2C50) (verified V4.Data.wmap2C100))) (join (join (verified V4.Data.wmap2C150) (verified V4.Data.wmap2C200)) (join (verified V4.Data.wmap2C250) (verified V4.Data.wmap2C300)))) (join (join (join (verified V4.Data.wmap2C350) (verified V4.Data.wmap2C400)) (join (verified V4.Data.wmap2C450) (verified V4.Data.wmap2C500))) (join (join (verified V4.Data.wmap2C550) (verified V4.Data.wmap2C600)) (join (verified V4.Data.wmap2C650) (verified V4.Data.wmap2C675)))))⟩
