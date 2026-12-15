import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr46 "wr46"
#table V4.Data.wy46 "wy46" 10
#kernel_true V4.Data.wmap46P : (full wr46 761287 750907).ok
#kernel_true V4.Data.wmap46C0 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 0 50
#kernel_true V4.Data.wmap46C50 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 50 50
#kernel_true V4.Data.wmap46C100 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 100 50
#kernel_true V4.Data.wmap46C150 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 150 50
#kernel_true V4.Data.wmap46C200 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 200 50
#kernel_true V4.Data.wmap46C250 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 250 50
#kernel_true V4.Data.wmap46C300 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 300 50
#kernel_true V4.Data.wmap46C350 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 350 50
#kernel_true V4.Data.wmap46C400 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 400 50
#kernel_true V4.Data.wmap46C450 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 450 50
#kernel_true V4.Data.wmap46C500 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 500 50
#kernel_true V4.Data.wmap46C550 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 550 50
#kernel_true V4.Data.wmap46C600 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 600 50
#kernel_true V4.Data.wmap46C650 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 650 25
#kernel_true V4.Data.wmap46C675 : batch (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 675 18
theorem V4.Data.wmap46 : Checked (full wr46 761287 750907) (atN hf) (project 750907 wf wy46 46) 693 := ⟨V4.Data.wmap46P,(join (join (join (verified V4.Data.wmap46C0) (join (verified V4.Data.wmap46C50) (verified V4.Data.wmap46C100))) (join (join (verified V4.Data.wmap46C150) (verified V4.Data.wmap46C200)) (join (verified V4.Data.wmap46C250) (verified V4.Data.wmap46C300)))) (join (join (join (verified V4.Data.wmap46C350) (verified V4.Data.wmap46C400)) (join (verified V4.Data.wmap46C450) (verified V4.Data.wmap46C500))) (join (join (verified V4.Data.wmap46C550) (verified V4.Data.wmap46C600)) (join (verified V4.Data.wmap46C650) (verified V4.Data.wmap46C675)))))⟩
