import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr78 "wr78"
#table V4.Data.wy78 "wy78" 10
#kernel_true V4.Data.wmap78P : (full wr78 761287 750907).ok
#kernel_true V4.Data.wmap78C0 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 0 50
#kernel_true V4.Data.wmap78C50 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 50 50
#kernel_true V4.Data.wmap78C100 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 100 50
#kernel_true V4.Data.wmap78C150 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 150 50
#kernel_true V4.Data.wmap78C200 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 200 50
#kernel_true V4.Data.wmap78C250 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 250 50
#kernel_true V4.Data.wmap78C300 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 300 50
#kernel_true V4.Data.wmap78C350 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 350 50
#kernel_true V4.Data.wmap78C400 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 400 50
#kernel_true V4.Data.wmap78C450 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 450 50
#kernel_true V4.Data.wmap78C500 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 500 50
#kernel_true V4.Data.wmap78C550 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 550 50
#kernel_true V4.Data.wmap78C600 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 600 50
#kernel_true V4.Data.wmap78C650 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 650 25
#kernel_true V4.Data.wmap78C675 : batch (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 675 18
theorem V4.Data.wmap78 : Checked (full wr78 761287 750907) (atN hf) (project 750907 wf wy78 78) 693 := ⟨V4.Data.wmap78P,(join (join (join (verified V4.Data.wmap78C0) (join (verified V4.Data.wmap78C50) (verified V4.Data.wmap78C100))) (join (join (verified V4.Data.wmap78C150) (verified V4.Data.wmap78C200)) (join (verified V4.Data.wmap78C250) (verified V4.Data.wmap78C300)))) (join (join (join (verified V4.Data.wmap78C350) (verified V4.Data.wmap78C400)) (join (verified V4.Data.wmap78C450) (verified V4.Data.wmap78C500))) (join (join (verified V4.Data.wmap78C550) (verified V4.Data.wmap78C600)) (join (verified V4.Data.wmap78C650) (verified V4.Data.wmap78C675)))))⟩
