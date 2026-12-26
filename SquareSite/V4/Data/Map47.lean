import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr47 "wr47"
#table V4.Data.wy47 "wy47" 10
#kernel_true V4.Data.wmap47P : (full wr47 761287 750907).ok
#kernel_true V4.Data.wmap47C0 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 0 50
#kernel_true V4.Data.wmap47C50 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 50 50
#kernel_true V4.Data.wmap47C100 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 100 50
#kernel_true V4.Data.wmap47C150 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 150 50
#kernel_true V4.Data.wmap47C200 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 200 50
#kernel_true V4.Data.wmap47C250 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 250 50
#kernel_true V4.Data.wmap47C300 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 300 50
#kernel_true V4.Data.wmap47C350 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 350 50
#kernel_true V4.Data.wmap47C400 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 400 50
#kernel_true V4.Data.wmap47C450 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 450 50
#kernel_true V4.Data.wmap47C500 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 500 50
#kernel_true V4.Data.wmap47C550 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 550 50
#kernel_true V4.Data.wmap47C600 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 600 50
#kernel_true V4.Data.wmap47C650 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 650 25
#kernel_true V4.Data.wmap47C675 : batch (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 675 18
theorem V4.Data.wmap47 : Checked (full wr47 761287 750907) (atN hf) (project 750907 wf wy47 47) 693 := ⟨V4.Data.wmap47P,(join (join (join (verified V4.Data.wmap47C0) (join (verified V4.Data.wmap47C50) (verified V4.Data.wmap47C100))) (join (join (verified V4.Data.wmap47C150) (verified V4.Data.wmap47C200)) (join (verified V4.Data.wmap47C250) (verified V4.Data.wmap47C300)))) (join (join (join (verified V4.Data.wmap47C350) (verified V4.Data.wmap47C400)) (join (verified V4.Data.wmap47C450) (verified V4.Data.wmap47C500))) (join (join (verified V4.Data.wmap47C550) (verified V4.Data.wmap47C600)) (join (verified V4.Data.wmap47C650) (verified V4.Data.wmap47C675)))))⟩
