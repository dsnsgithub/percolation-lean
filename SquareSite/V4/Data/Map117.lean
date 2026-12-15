import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr117 "wr117"
#table V4.Data.wy117 "wy117" 10
#kernel_true V4.Data.wmap117P : (full wr117 761287 750907).ok
#kernel_true V4.Data.wmap117C0 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 0 50
#kernel_true V4.Data.wmap117C50 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 50 50
#kernel_true V4.Data.wmap117C100 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 100 50
#kernel_true V4.Data.wmap117C150 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 150 50
#kernel_true V4.Data.wmap117C200 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 200 50
#kernel_true V4.Data.wmap117C250 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 250 50
#kernel_true V4.Data.wmap117C300 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 300 50
#kernel_true V4.Data.wmap117C350 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 350 50
#kernel_true V4.Data.wmap117C400 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 400 50
#kernel_true V4.Data.wmap117C450 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 450 50
#kernel_true V4.Data.wmap117C500 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 500 50
#kernel_true V4.Data.wmap117C550 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 550 50
#kernel_true V4.Data.wmap117C600 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 600 50
#kernel_true V4.Data.wmap117C650 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 650 25
#kernel_true V4.Data.wmap117C675 : batch (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 675 18
theorem V4.Data.wmap117 : Checked (full wr117 761287 750907) (atN hf) (project 750907 wf wy117 117) 693 := ⟨V4.Data.wmap117P,(join (join (join (verified V4.Data.wmap117C0) (join (verified V4.Data.wmap117C50) (verified V4.Data.wmap117C100))) (join (join (verified V4.Data.wmap117C150) (verified V4.Data.wmap117C200)) (join (verified V4.Data.wmap117C250) (verified V4.Data.wmap117C300)))) (join (join (join (verified V4.Data.wmap117C350) (verified V4.Data.wmap117C400)) (join (verified V4.Data.wmap117C450) (verified V4.Data.wmap117C500))) (join (join (verified V4.Data.wmap117C550) (verified V4.Data.wmap117C600)) (join (verified V4.Data.wmap117C650) (verified V4.Data.wmap117C675)))))⟩
