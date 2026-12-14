import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr37 "wr37"
#table V4.Data.wy37 "wy37" 10
#kernel_true V4.Data.wmap37P : (full wr37 761287 750907).ok
#kernel_true V4.Data.wmap37C0 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 0 50
#kernel_true V4.Data.wmap37C50 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 50 50
#kernel_true V4.Data.wmap37C100 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 100 50
#kernel_true V4.Data.wmap37C150 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 150 50
#kernel_true V4.Data.wmap37C200 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 200 50
#kernel_true V4.Data.wmap37C250 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 250 50
#kernel_true V4.Data.wmap37C300 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 300 50
#kernel_true V4.Data.wmap37C350 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 350 50
#kernel_true V4.Data.wmap37C400 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 400 50
#kernel_true V4.Data.wmap37C450 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 450 50
#kernel_true V4.Data.wmap37C500 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 500 50
#kernel_true V4.Data.wmap37C550 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 550 50
#kernel_true V4.Data.wmap37C600 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 600 50
#kernel_true V4.Data.wmap37C650 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 650 25
#kernel_true V4.Data.wmap37C675 : batch (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 675 18
theorem V4.Data.wmap37 : Checked (full wr37 761287 750907) (atN hf) (project 750907 wf wy37 37) 693 := ⟨V4.Data.wmap37P,(join (join (join (verified V4.Data.wmap37C0) (join (verified V4.Data.wmap37C50) (verified V4.Data.wmap37C100))) (join (join (verified V4.Data.wmap37C150) (verified V4.Data.wmap37C200)) (join (verified V4.Data.wmap37C250) (verified V4.Data.wmap37C300)))) (join (join (join (verified V4.Data.wmap37C350) (verified V4.Data.wmap37C400)) (join (verified V4.Data.wmap37C450) (verified V4.Data.wmap37C500))) (join (join (verified V4.Data.wmap37C550) (verified V4.Data.wmap37C600)) (join (verified V4.Data.wmap37C650) (verified V4.Data.wmap37C675)))))⟩
