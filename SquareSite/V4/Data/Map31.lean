import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr31 "wr31"
#table V4.Data.wy31 "wy31" 10
#kernel_true V4.Data.wmap31P : (full wr31 761287 750907).ok
#kernel_true V4.Data.wmap31C0 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 0 50
#kernel_true V4.Data.wmap31C50 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 50 50
#kernel_true V4.Data.wmap31C100 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 100 50
#kernel_true V4.Data.wmap31C150 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 150 50
#kernel_true V4.Data.wmap31C200 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 200 50
#kernel_true V4.Data.wmap31C250 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 250 50
#kernel_true V4.Data.wmap31C300 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 300 50
#kernel_true V4.Data.wmap31C350 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 350 50
#kernel_true V4.Data.wmap31C400 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 400 50
#kernel_true V4.Data.wmap31C450 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 450 50
#kernel_true V4.Data.wmap31C500 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 500 50
#kernel_true V4.Data.wmap31C550 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 550 50
#kernel_true V4.Data.wmap31C600 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 600 50
#kernel_true V4.Data.wmap31C650 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 650 25
#kernel_true V4.Data.wmap31C675 : batch (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 675 18
theorem V4.Data.wmap31 : Checked (full wr31 761287 750907) (atN hf) (project 750907 wf wy31 31) 693 := ⟨V4.Data.wmap31P,(join (join (join (verified V4.Data.wmap31C0) (join (verified V4.Data.wmap31C50) (verified V4.Data.wmap31C100))) (join (join (verified V4.Data.wmap31C150) (verified V4.Data.wmap31C200)) (join (verified V4.Data.wmap31C250) (verified V4.Data.wmap31C300)))) (join (join (join (verified V4.Data.wmap31C350) (verified V4.Data.wmap31C400)) (join (verified V4.Data.wmap31C450) (verified V4.Data.wmap31C500))) (join (join (verified V4.Data.wmap31C550) (verified V4.Data.wmap31C600)) (join (verified V4.Data.wmap31C650) (verified V4.Data.wmap31C675)))))⟩
