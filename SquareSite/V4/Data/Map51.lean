import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr51 "wr51"
#table V4.Data.wy51 "wy51" 10
#kernel_true V4.Data.wmap51P : (full wr51 761287 750907).ok
#kernel_true V4.Data.wmap51C0 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 0 50
#kernel_true V4.Data.wmap51C50 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 50 50
#kernel_true V4.Data.wmap51C100 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 100 50
#kernel_true V4.Data.wmap51C150 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 150 50
#kernel_true V4.Data.wmap51C200 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 200 50
#kernel_true V4.Data.wmap51C250 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 250 50
#kernel_true V4.Data.wmap51C300 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 300 50
#kernel_true V4.Data.wmap51C350 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 350 50
#kernel_true V4.Data.wmap51C400 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 400 50
#kernel_true V4.Data.wmap51C450 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 450 50
#kernel_true V4.Data.wmap51C500 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 500 50
#kernel_true V4.Data.wmap51C550 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 550 50
#kernel_true V4.Data.wmap51C600 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 600 50
#kernel_true V4.Data.wmap51C650 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 650 25
#kernel_true V4.Data.wmap51C675 : batch (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 675 18
theorem V4.Data.wmap51 : Checked (full wr51 761287 750907) (atN hf) (project 750907 wf wy51 51) 693 := ⟨V4.Data.wmap51P,(join (join (join (verified V4.Data.wmap51C0) (join (verified V4.Data.wmap51C50) (verified V4.Data.wmap51C100))) (join (join (verified V4.Data.wmap51C150) (verified V4.Data.wmap51C200)) (join (verified V4.Data.wmap51C250) (verified V4.Data.wmap51C300)))) (join (join (join (verified V4.Data.wmap51C350) (verified V4.Data.wmap51C400)) (join (verified V4.Data.wmap51C450) (verified V4.Data.wmap51C500))) (join (join (verified V4.Data.wmap51C550) (verified V4.Data.wmap51C600)) (join (verified V4.Data.wmap51C650) (verified V4.Data.wmap51C675)))))⟩
