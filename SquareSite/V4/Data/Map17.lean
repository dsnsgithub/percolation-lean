import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr17 "wr17"
#table V4.Data.wy17 "wy17" 10
#kernel_true V4.Data.wmap17P : (full wr17 761287 750907).ok
#kernel_true V4.Data.wmap17C0 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 0 50
#kernel_true V4.Data.wmap17C50 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 50 50
#kernel_true V4.Data.wmap17C100 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 100 50
#kernel_true V4.Data.wmap17C150 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 150 50
#kernel_true V4.Data.wmap17C200 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 200 50
#kernel_true V4.Data.wmap17C250 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 250 50
#kernel_true V4.Data.wmap17C300 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 300 50
#kernel_true V4.Data.wmap17C350 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 350 50
#kernel_true V4.Data.wmap17C400 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 400 50
#kernel_true V4.Data.wmap17C450 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 450 50
#kernel_true V4.Data.wmap17C500 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 500 50
#kernel_true V4.Data.wmap17C550 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 550 50
#kernel_true V4.Data.wmap17C600 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 600 50
#kernel_true V4.Data.wmap17C650 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 650 25
#kernel_true V4.Data.wmap17C675 : batch (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 675 18
theorem V4.Data.wmap17 : Checked (full wr17 761287 750907) (atN hf) (project 750907 wf wy17 17) 693 := ⟨V4.Data.wmap17P,(join (join (join (verified V4.Data.wmap17C0) (join (verified V4.Data.wmap17C50) (verified V4.Data.wmap17C100))) (join (join (verified V4.Data.wmap17C150) (verified V4.Data.wmap17C200)) (join (verified V4.Data.wmap17C250) (verified V4.Data.wmap17C300)))) (join (join (join (verified V4.Data.wmap17C350) (verified V4.Data.wmap17C400)) (join (verified V4.Data.wmap17C450) (verified V4.Data.wmap17C500))) (join (join (verified V4.Data.wmap17C550) (verified V4.Data.wmap17C600)) (join (verified V4.Data.wmap17C650) (verified V4.Data.wmap17C675)))))⟩
