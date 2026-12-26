import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr49 "wr49"
#table V4.Data.wy49 "wy49" 10
#kernel_true V4.Data.wmap49P : (full wr49 761287 750907).ok
#kernel_true V4.Data.wmap49C0 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 0 50
#kernel_true V4.Data.wmap49C50 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 50 50
#kernel_true V4.Data.wmap49C100 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 100 50
#kernel_true V4.Data.wmap49C150 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 150 50
#kernel_true V4.Data.wmap49C200 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 200 50
#kernel_true V4.Data.wmap49C250 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 250 50
#kernel_true V4.Data.wmap49C300 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 300 50
#kernel_true V4.Data.wmap49C350 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 350 50
#kernel_true V4.Data.wmap49C400 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 400 50
#kernel_true V4.Data.wmap49C450 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 450 50
#kernel_true V4.Data.wmap49C500 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 500 50
#kernel_true V4.Data.wmap49C550 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 550 50
#kernel_true V4.Data.wmap49C600 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 600 50
#kernel_true V4.Data.wmap49C650 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 650 25
#kernel_true V4.Data.wmap49C675 : batch (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 675 18
theorem V4.Data.wmap49 : Checked (full wr49 761287 750907) (atN hf) (project 750907 wf wy49 49) 693 := ⟨V4.Data.wmap49P,(join (join (join (verified V4.Data.wmap49C0) (join (verified V4.Data.wmap49C50) (verified V4.Data.wmap49C100))) (join (join (verified V4.Data.wmap49C150) (verified V4.Data.wmap49C200)) (join (verified V4.Data.wmap49C250) (verified V4.Data.wmap49C300)))) (join (join (join (verified V4.Data.wmap49C350) (verified V4.Data.wmap49C400)) (join (verified V4.Data.wmap49C450) (verified V4.Data.wmap49C500))) (join (join (verified V4.Data.wmap49C550) (verified V4.Data.wmap49C600)) (join (verified V4.Data.wmap49C650) (verified V4.Data.wmap49C675)))))⟩
