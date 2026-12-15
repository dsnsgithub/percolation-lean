import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr55 "wr55"
#table V4.Data.wy55 "wy55" 10
#kernel_true V4.Data.wmap55P : (full wr55 761287 750907).ok
#kernel_true V4.Data.wmap55C0 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 0 50
#kernel_true V4.Data.wmap55C50 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 50 50
#kernel_true V4.Data.wmap55C100 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 100 50
#kernel_true V4.Data.wmap55C150 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 150 50
#kernel_true V4.Data.wmap55C200 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 200 50
#kernel_true V4.Data.wmap55C250 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 250 50
#kernel_true V4.Data.wmap55C300 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 300 50
#kernel_true V4.Data.wmap55C350 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 350 50
#kernel_true V4.Data.wmap55C400 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 400 50
#kernel_true V4.Data.wmap55C450 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 450 50
#kernel_true V4.Data.wmap55C500 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 500 50
#kernel_true V4.Data.wmap55C550 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 550 50
#kernel_true V4.Data.wmap55C600 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 600 50
#kernel_true V4.Data.wmap55C650 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 650 25
#kernel_true V4.Data.wmap55C675 : batch (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 675 18
theorem V4.Data.wmap55 : Checked (full wr55 761287 750907) (atN hf) (project 750907 wf wy55 55) 693 := ⟨V4.Data.wmap55P,(join (join (join (verified V4.Data.wmap55C0) (join (verified V4.Data.wmap55C50) (verified V4.Data.wmap55C100))) (join (join (verified V4.Data.wmap55C150) (verified V4.Data.wmap55C200)) (join (verified V4.Data.wmap55C250) (verified V4.Data.wmap55C300)))) (join (join (join (verified V4.Data.wmap55C350) (verified V4.Data.wmap55C400)) (join (verified V4.Data.wmap55C450) (verified V4.Data.wmap55C500))) (join (join (verified V4.Data.wmap55C550) (verified V4.Data.wmap55C600)) (join (verified V4.Data.wmap55C650) (verified V4.Data.wmap55C675)))))⟩
