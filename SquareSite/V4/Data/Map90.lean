import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr90 "wr90"
#table V4.Data.wy90 "wy90" 10
#kernel_true V4.Data.wmap90P : (full wr90 761287 750907).ok
#kernel_true V4.Data.wmap90C0 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 0 50
#kernel_true V4.Data.wmap90C50 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 50 50
#kernel_true V4.Data.wmap90C100 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 100 50
#kernel_true V4.Data.wmap90C150 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 150 50
#kernel_true V4.Data.wmap90C200 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 200 50
#kernel_true V4.Data.wmap90C250 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 250 50
#kernel_true V4.Data.wmap90C300 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 300 50
#kernel_true V4.Data.wmap90C350 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 350 50
#kernel_true V4.Data.wmap90C400 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 400 50
#kernel_true V4.Data.wmap90C450 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 450 50
#kernel_true V4.Data.wmap90C500 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 500 50
#kernel_true V4.Data.wmap90C550 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 550 50
#kernel_true V4.Data.wmap90C600 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 600 50
#kernel_true V4.Data.wmap90C650 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 650 25
#kernel_true V4.Data.wmap90C675 : batch (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 675 18
theorem V4.Data.wmap90 : Checked (full wr90 761287 750907) (atN hf) (project 750907 wf wy90 90) 693 := ⟨V4.Data.wmap90P,(join (join (join (verified V4.Data.wmap90C0) (join (verified V4.Data.wmap90C50) (verified V4.Data.wmap90C100))) (join (join (verified V4.Data.wmap90C150) (verified V4.Data.wmap90C200)) (join (verified V4.Data.wmap90C250) (verified V4.Data.wmap90C300)))) (join (join (join (verified V4.Data.wmap90C350) (verified V4.Data.wmap90C400)) (join (verified V4.Data.wmap90C450) (verified V4.Data.wmap90C500))) (join (join (verified V4.Data.wmap90C550) (verified V4.Data.wmap90C600)) (join (verified V4.Data.wmap90C650) (verified V4.Data.wmap90C675)))))⟩
