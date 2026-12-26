import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr25 "wr25"
#table V4.Data.wy25 "wy25" 10
#kernel_true V4.Data.wmap25P : (full wr25 761287 750907).ok
#kernel_true V4.Data.wmap25C0 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 0 50
#kernel_true V4.Data.wmap25C50 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 50 50
#kernel_true V4.Data.wmap25C100 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 100 50
#kernel_true V4.Data.wmap25C150 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 150 50
#kernel_true V4.Data.wmap25C200 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 200 50
#kernel_true V4.Data.wmap25C250 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 250 50
#kernel_true V4.Data.wmap25C300 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 300 50
#kernel_true V4.Data.wmap25C350 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 350 50
#kernel_true V4.Data.wmap25C400 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 400 50
#kernel_true V4.Data.wmap25C450 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 450 50
#kernel_true V4.Data.wmap25C500 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 500 50
#kernel_true V4.Data.wmap25C550 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 550 50
#kernel_true V4.Data.wmap25C600 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 600 50
#kernel_true V4.Data.wmap25C650 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 650 25
#kernel_true V4.Data.wmap25C675 : batch (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 675 18
theorem V4.Data.wmap25 : Checked (full wr25 761287 750907) (atN hf) (project 750907 wf wy25 25) 693 := ⟨V4.Data.wmap25P,(join (join (join (verified V4.Data.wmap25C0) (join (verified V4.Data.wmap25C50) (verified V4.Data.wmap25C100))) (join (join (verified V4.Data.wmap25C150) (verified V4.Data.wmap25C200)) (join (verified V4.Data.wmap25C250) (verified V4.Data.wmap25C300)))) (join (join (join (verified V4.Data.wmap25C350) (verified V4.Data.wmap25C400)) (join (verified V4.Data.wmap25C450) (verified V4.Data.wmap25C500))) (join (join (verified V4.Data.wmap25C550) (verified V4.Data.wmap25C600)) (join (verified V4.Data.wmap25C650) (verified V4.Data.wmap25C675)))))⟩
