import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr119 "wr119"
#table V4.Data.wy119 "wy119" 10
#kernel_true V4.Data.wmap119P : (full wr119 761287 750907).ok
#kernel_true V4.Data.wmap119C0 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 0 50
#kernel_true V4.Data.wmap119C50 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 50 50
#kernel_true V4.Data.wmap119C100 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 100 50
#kernel_true V4.Data.wmap119C150 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 150 50
#kernel_true V4.Data.wmap119C200 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 200 50
#kernel_true V4.Data.wmap119C250 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 250 50
#kernel_true V4.Data.wmap119C300 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 300 50
#kernel_true V4.Data.wmap119C350 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 350 50
#kernel_true V4.Data.wmap119C400 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 400 50
#kernel_true V4.Data.wmap119C450 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 450 50
#kernel_true V4.Data.wmap119C500 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 500 50
#kernel_true V4.Data.wmap119C550 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 550 50
#kernel_true V4.Data.wmap119C600 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 600 50
#kernel_true V4.Data.wmap119C650 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 650 25
#kernel_true V4.Data.wmap119C675 : batch (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 675 18
theorem V4.Data.wmap119 : Checked (full wr119 761287 750907) (atN hf) (project 750907 wf wy119 119) 693 := ⟨V4.Data.wmap119P,(join (join (join (verified V4.Data.wmap119C0) (join (verified V4.Data.wmap119C50) (verified V4.Data.wmap119C100))) (join (join (verified V4.Data.wmap119C150) (verified V4.Data.wmap119C200)) (join (verified V4.Data.wmap119C250) (verified V4.Data.wmap119C300)))) (join (join (join (verified V4.Data.wmap119C350) (verified V4.Data.wmap119C400)) (join (verified V4.Data.wmap119C450) (verified V4.Data.wmap119C500))) (join (join (verified V4.Data.wmap119C550) (verified V4.Data.wmap119C600)) (join (verified V4.Data.wmap119C650) (verified V4.Data.wmap119C675)))))⟩
