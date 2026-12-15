import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr94 "wr94"
#table V4.Data.wy94 "wy94" 10
#kernel_true V4.Data.wmap94P : (full wr94 761287 750907).ok
#kernel_true V4.Data.wmap94C0 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 0 50
#kernel_true V4.Data.wmap94C50 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 50 50
#kernel_true V4.Data.wmap94C100 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 100 50
#kernel_true V4.Data.wmap94C150 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 150 50
#kernel_true V4.Data.wmap94C200 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 200 50
#kernel_true V4.Data.wmap94C250 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 250 50
#kernel_true V4.Data.wmap94C300 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 300 50
#kernel_true V4.Data.wmap94C350 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 350 50
#kernel_true V4.Data.wmap94C400 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 400 50
#kernel_true V4.Data.wmap94C450 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 450 50
#kernel_true V4.Data.wmap94C500 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 500 50
#kernel_true V4.Data.wmap94C550 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 550 50
#kernel_true V4.Data.wmap94C600 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 600 50
#kernel_true V4.Data.wmap94C650 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 650 25
#kernel_true V4.Data.wmap94C675 : batch (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 675 18
theorem V4.Data.wmap94 : Checked (full wr94 761287 750907) (atN hf) (project 750907 wf wy94 94) 693 := ⟨V4.Data.wmap94P,(join (join (join (verified V4.Data.wmap94C0) (join (verified V4.Data.wmap94C50) (verified V4.Data.wmap94C100))) (join (join (verified V4.Data.wmap94C150) (verified V4.Data.wmap94C200)) (join (verified V4.Data.wmap94C250) (verified V4.Data.wmap94C300)))) (join (join (join (verified V4.Data.wmap94C350) (verified V4.Data.wmap94C400)) (join (verified V4.Data.wmap94C450) (verified V4.Data.wmap94C500))) (join (join (verified V4.Data.wmap94C550) (verified V4.Data.wmap94C600)) (join (verified V4.Data.wmap94C650) (verified V4.Data.wmap94C675)))))⟩
