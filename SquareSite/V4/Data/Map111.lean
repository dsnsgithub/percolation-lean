import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr111 "wr111"
#table V4.Data.wy111 "wy111" 10
#kernel_true V4.Data.wmap111P : (full wr111 761287 750907).ok
#kernel_true V4.Data.wmap111C0 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 0 50
#kernel_true V4.Data.wmap111C50 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 50 50
#kernel_true V4.Data.wmap111C100 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 100 50
#kernel_true V4.Data.wmap111C150 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 150 50
#kernel_true V4.Data.wmap111C200 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 200 50
#kernel_true V4.Data.wmap111C250 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 250 50
#kernel_true V4.Data.wmap111C300 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 300 50
#kernel_true V4.Data.wmap111C350 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 350 50
#kernel_true V4.Data.wmap111C400 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 400 50
#kernel_true V4.Data.wmap111C450 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 450 50
#kernel_true V4.Data.wmap111C500 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 500 50
#kernel_true V4.Data.wmap111C550 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 550 50
#kernel_true V4.Data.wmap111C600 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 600 50
#kernel_true V4.Data.wmap111C650 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 650 25
#kernel_true V4.Data.wmap111C675 : batch (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 675 18
theorem V4.Data.wmap111 : Checked (full wr111 761287 750907) (atN hf) (project 750907 wf wy111 111) 693 := ⟨V4.Data.wmap111P,(join (join (join (verified V4.Data.wmap111C0) (join (verified V4.Data.wmap111C50) (verified V4.Data.wmap111C100))) (join (join (verified V4.Data.wmap111C150) (verified V4.Data.wmap111C200)) (join (verified V4.Data.wmap111C250) (verified V4.Data.wmap111C300)))) (join (join (join (verified V4.Data.wmap111C350) (verified V4.Data.wmap111C400)) (join (verified V4.Data.wmap111C450) (verified V4.Data.wmap111C500))) (join (join (verified V4.Data.wmap111C550) (verified V4.Data.wmap111C600)) (join (verified V4.Data.wmap111C650) (verified V4.Data.wmap111C675)))))⟩
