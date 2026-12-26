import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr12 "wr12"
#table V4.Data.wy12 "wy12" 10
#kernel_true V4.Data.wmap12P : (full wr12 761287 750907).ok
#kernel_true V4.Data.wmap12C0 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 0 50
#kernel_true V4.Data.wmap12C50 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 50 50
#kernel_true V4.Data.wmap12C100 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 100 50
#kernel_true V4.Data.wmap12C150 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 150 50
#kernel_true V4.Data.wmap12C200 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 200 50
#kernel_true V4.Data.wmap12C250 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 250 50
#kernel_true V4.Data.wmap12C300 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 300 50
#kernel_true V4.Data.wmap12C350 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 350 50
#kernel_true V4.Data.wmap12C400 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 400 50
#kernel_true V4.Data.wmap12C450 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 450 50
#kernel_true V4.Data.wmap12C500 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 500 50
#kernel_true V4.Data.wmap12C550 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 550 50
#kernel_true V4.Data.wmap12C600 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 600 50
#kernel_true V4.Data.wmap12C650 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 650 25
#kernel_true V4.Data.wmap12C675 : batch (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 675 18
theorem V4.Data.wmap12 : Checked (full wr12 761287 750907) (atN hf) (project 750907 wf wy12 12) 693 := ⟨V4.Data.wmap12P,(join (join (join (verified V4.Data.wmap12C0) (join (verified V4.Data.wmap12C50) (verified V4.Data.wmap12C100))) (join (join (verified V4.Data.wmap12C150) (verified V4.Data.wmap12C200)) (join (verified V4.Data.wmap12C250) (verified V4.Data.wmap12C300)))) (join (join (join (verified V4.Data.wmap12C350) (verified V4.Data.wmap12C400)) (join (verified V4.Data.wmap12C450) (verified V4.Data.wmap12C500))) (join (join (verified V4.Data.wmap12C550) (verified V4.Data.wmap12C600)) (join (verified V4.Data.wmap12C650) (verified V4.Data.wmap12C675)))))⟩
