import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr96 "wr96"
#table V4.Data.wy96 "wy96" 10
#kernel_true V4.Data.wmap96P : (full wr96 761287 750907).ok
#kernel_true V4.Data.wmap96C0 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 0 50
#kernel_true V4.Data.wmap96C50 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 50 50
#kernel_true V4.Data.wmap96C100 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 100 50
#kernel_true V4.Data.wmap96C150 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 150 50
#kernel_true V4.Data.wmap96C200 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 200 50
#kernel_true V4.Data.wmap96C250 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 250 50
#kernel_true V4.Data.wmap96C300 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 300 50
#kernel_true V4.Data.wmap96C350 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 350 50
#kernel_true V4.Data.wmap96C400 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 400 50
#kernel_true V4.Data.wmap96C450 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 450 50
#kernel_true V4.Data.wmap96C500 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 500 50
#kernel_true V4.Data.wmap96C550 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 550 50
#kernel_true V4.Data.wmap96C600 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 600 50
#kernel_true V4.Data.wmap96C650 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 650 25
#kernel_true V4.Data.wmap96C675 : batch (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 675 18
theorem V4.Data.wmap96 : Checked (full wr96 761287 750907) (atN hf) (project 750907 wf wy96 96) 693 := ⟨V4.Data.wmap96P,(join (join (join (verified V4.Data.wmap96C0) (join (verified V4.Data.wmap96C50) (verified V4.Data.wmap96C100))) (join (join (verified V4.Data.wmap96C150) (verified V4.Data.wmap96C200)) (join (verified V4.Data.wmap96C250) (verified V4.Data.wmap96C300)))) (join (join (join (verified V4.Data.wmap96C350) (verified V4.Data.wmap96C400)) (join (verified V4.Data.wmap96C450) (verified V4.Data.wmap96C500))) (join (join (verified V4.Data.wmap96C550) (verified V4.Data.wmap96C600)) (join (verified V4.Data.wmap96C650) (verified V4.Data.wmap96C675)))))⟩
