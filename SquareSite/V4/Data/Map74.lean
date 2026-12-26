import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr74 "wr74"
#table V4.Data.wy74 "wy74" 10
#kernel_true V4.Data.wmap74P : (full wr74 761287 750907).ok
#kernel_true V4.Data.wmap74C0 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 0 50
#kernel_true V4.Data.wmap74C50 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 50 50
#kernel_true V4.Data.wmap74C100 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 100 50
#kernel_true V4.Data.wmap74C150 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 150 50
#kernel_true V4.Data.wmap74C200 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 200 50
#kernel_true V4.Data.wmap74C250 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 250 50
#kernel_true V4.Data.wmap74C300 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 300 50
#kernel_true V4.Data.wmap74C350 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 350 50
#kernel_true V4.Data.wmap74C400 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 400 50
#kernel_true V4.Data.wmap74C450 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 450 50
#kernel_true V4.Data.wmap74C500 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 500 50
#kernel_true V4.Data.wmap74C550 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 550 50
#kernel_true V4.Data.wmap74C600 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 600 50
#kernel_true V4.Data.wmap74C650 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 650 25
#kernel_true V4.Data.wmap74C675 : batch (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 675 18
theorem V4.Data.wmap74 : Checked (full wr74 761287 750907) (atN hf) (project 750907 wf wy74 74) 693 := ⟨V4.Data.wmap74P,(join (join (join (verified V4.Data.wmap74C0) (join (verified V4.Data.wmap74C50) (verified V4.Data.wmap74C100))) (join (join (verified V4.Data.wmap74C150) (verified V4.Data.wmap74C200)) (join (verified V4.Data.wmap74C250) (verified V4.Data.wmap74C300)))) (join (join (join (verified V4.Data.wmap74C350) (verified V4.Data.wmap74C400)) (join (verified V4.Data.wmap74C450) (verified V4.Data.wmap74C500))) (join (join (verified V4.Data.wmap74C550) (verified V4.Data.wmap74C600)) (join (verified V4.Data.wmap74C650) (verified V4.Data.wmap74C675)))))⟩
