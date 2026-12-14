import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr65 "wr65"
#table V4.Data.wy65 "wy65" 10
#kernel_true V4.Data.wmap65P : (full wr65 761287 750907).ok
#kernel_true V4.Data.wmap65C0 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 0 50
#kernel_true V4.Data.wmap65C50 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 50 50
#kernel_true V4.Data.wmap65C100 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 100 50
#kernel_true V4.Data.wmap65C150 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 150 50
#kernel_true V4.Data.wmap65C200 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 200 50
#kernel_true V4.Data.wmap65C250 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 250 50
#kernel_true V4.Data.wmap65C300 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 300 50
#kernel_true V4.Data.wmap65C350 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 350 50
#kernel_true V4.Data.wmap65C400 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 400 50
#kernel_true V4.Data.wmap65C450 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 450 50
#kernel_true V4.Data.wmap65C500 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 500 50
#kernel_true V4.Data.wmap65C550 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 550 50
#kernel_true V4.Data.wmap65C600 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 600 50
#kernel_true V4.Data.wmap65C650 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 650 25
#kernel_true V4.Data.wmap65C675 : batch (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 675 18
theorem V4.Data.wmap65 : Checked (full wr65 761287 750907) (atN hf) (project 750907 wf wy65 65) 693 := ⟨V4.Data.wmap65P,(join (join (join (verified V4.Data.wmap65C0) (join (verified V4.Data.wmap65C50) (verified V4.Data.wmap65C100))) (join (join (verified V4.Data.wmap65C150) (verified V4.Data.wmap65C200)) (join (verified V4.Data.wmap65C250) (verified V4.Data.wmap65C300)))) (join (join (join (verified V4.Data.wmap65C350) (verified V4.Data.wmap65C400)) (join (verified V4.Data.wmap65C450) (verified V4.Data.wmap65C500))) (join (join (verified V4.Data.wmap65C550) (verified V4.Data.wmap65C600)) (join (verified V4.Data.wmap65C650) (verified V4.Data.wmap65C675)))))⟩
