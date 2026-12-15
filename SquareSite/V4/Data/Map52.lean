import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr52 "wr52"
#table V4.Data.wy52 "wy52" 10
#kernel_true V4.Data.wmap52P : (full wr52 761287 750907).ok
#kernel_true V4.Data.wmap52C0 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 0 50
#kernel_true V4.Data.wmap52C50 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 50 50
#kernel_true V4.Data.wmap52C100 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 100 50
#kernel_true V4.Data.wmap52C150 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 150 50
#kernel_true V4.Data.wmap52C200 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 200 50
#kernel_true V4.Data.wmap52C250 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 250 50
#kernel_true V4.Data.wmap52C300 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 300 50
#kernel_true V4.Data.wmap52C350 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 350 50
#kernel_true V4.Data.wmap52C400 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 400 50
#kernel_true V4.Data.wmap52C450 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 450 50
#kernel_true V4.Data.wmap52C500 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 500 50
#kernel_true V4.Data.wmap52C550 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 550 50
#kernel_true V4.Data.wmap52C600 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 600 50
#kernel_true V4.Data.wmap52C650 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 650 25
#kernel_true V4.Data.wmap52C675 : batch (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 675 18
theorem V4.Data.wmap52 : Checked (full wr52 761287 750907) (atN hf) (project 750907 wf wy52 52) 693 := ⟨V4.Data.wmap52P,(join (join (join (verified V4.Data.wmap52C0) (join (verified V4.Data.wmap52C50) (verified V4.Data.wmap52C100))) (join (join (verified V4.Data.wmap52C150) (verified V4.Data.wmap52C200)) (join (verified V4.Data.wmap52C250) (verified V4.Data.wmap52C300)))) (join (join (join (verified V4.Data.wmap52C350) (verified V4.Data.wmap52C400)) (join (verified V4.Data.wmap52C450) (verified V4.Data.wmap52C500))) (join (join (verified V4.Data.wmap52C550) (verified V4.Data.wmap52C600)) (join (verified V4.Data.wmap52C650) (verified V4.Data.wmap52C675)))))⟩
