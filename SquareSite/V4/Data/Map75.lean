import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr75 "wr75"
#table V4.Data.wy75 "wy75" 10
#kernel_true V4.Data.wmap75P : (full wr75 761287 750907).ok
#kernel_true V4.Data.wmap75C0 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 0 50
#kernel_true V4.Data.wmap75C50 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 50 50
#kernel_true V4.Data.wmap75C100 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 100 50
#kernel_true V4.Data.wmap75C150 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 150 50
#kernel_true V4.Data.wmap75C200 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 200 50
#kernel_true V4.Data.wmap75C250 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 250 50
#kernel_true V4.Data.wmap75C300 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 300 50
#kernel_true V4.Data.wmap75C350 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 350 50
#kernel_true V4.Data.wmap75C400 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 400 50
#kernel_true V4.Data.wmap75C450 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 450 50
#kernel_true V4.Data.wmap75C500 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 500 50
#kernel_true V4.Data.wmap75C550 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 550 50
#kernel_true V4.Data.wmap75C600 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 600 50
#kernel_true V4.Data.wmap75C650 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 650 25
#kernel_true V4.Data.wmap75C675 : batch (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 675 18
theorem V4.Data.wmap75 : Checked (full wr75 761287 750907) (atN hf) (project 750907 wf wy75 75) 693 := ⟨V4.Data.wmap75P,(join (join (join (verified V4.Data.wmap75C0) (join (verified V4.Data.wmap75C50) (verified V4.Data.wmap75C100))) (join (join (verified V4.Data.wmap75C150) (verified V4.Data.wmap75C200)) (join (verified V4.Data.wmap75C250) (verified V4.Data.wmap75C300)))) (join (join (join (verified V4.Data.wmap75C350) (verified V4.Data.wmap75C400)) (join (verified V4.Data.wmap75C450) (verified V4.Data.wmap75C500))) (join (join (verified V4.Data.wmap75C550) (verified V4.Data.wmap75C600)) (join (verified V4.Data.wmap75C650) (verified V4.Data.wmap75C675)))))⟩
