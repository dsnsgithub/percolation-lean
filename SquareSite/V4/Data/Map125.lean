import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr125 "wr125"
#table V4.Data.wy125 "wy125" 10
#kernel_true V4.Data.wmap125P : (full wr125 761287 750907).ok
#kernel_true V4.Data.wmap125C0 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 0 50
#kernel_true V4.Data.wmap125C50 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 50 50
#kernel_true V4.Data.wmap125C100 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 100 50
#kernel_true V4.Data.wmap125C150 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 150 50
#kernel_true V4.Data.wmap125C200 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 200 50
#kernel_true V4.Data.wmap125C250 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 250 50
#kernel_true V4.Data.wmap125C300 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 300 50
#kernel_true V4.Data.wmap125C350 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 350 50
#kernel_true V4.Data.wmap125C400 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 400 50
#kernel_true V4.Data.wmap125C450 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 450 50
#kernel_true V4.Data.wmap125C500 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 500 50
#kernel_true V4.Data.wmap125C550 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 550 50
#kernel_true V4.Data.wmap125C600 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 600 50
#kernel_true V4.Data.wmap125C650 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 650 25
#kernel_true V4.Data.wmap125C675 : batch (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 675 18
theorem V4.Data.wmap125 : Checked (full wr125 761287 750907) (atN hf) (project 750907 wf wy125 125) 693 := ⟨V4.Data.wmap125P,(join (join (join (verified V4.Data.wmap125C0) (join (verified V4.Data.wmap125C50) (verified V4.Data.wmap125C100))) (join (join (verified V4.Data.wmap125C150) (verified V4.Data.wmap125C200)) (join (verified V4.Data.wmap125C250) (verified V4.Data.wmap125C300)))) (join (join (join (verified V4.Data.wmap125C350) (verified V4.Data.wmap125C400)) (join (verified V4.Data.wmap125C450) (verified V4.Data.wmap125C500))) (join (join (verified V4.Data.wmap125C550) (verified V4.Data.wmap125C600)) (join (verified V4.Data.wmap125C650) (verified V4.Data.wmap125C675)))))⟩
