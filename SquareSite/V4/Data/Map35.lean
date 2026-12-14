import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr35 "wr35"
#table V4.Data.wy35 "wy35" 10
#kernel_true V4.Data.wmap35P : (full wr35 761287 750907).ok
#kernel_true V4.Data.wmap35C0 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 0 50
#kernel_true V4.Data.wmap35C50 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 50 50
#kernel_true V4.Data.wmap35C100 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 100 50
#kernel_true V4.Data.wmap35C150 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 150 50
#kernel_true V4.Data.wmap35C200 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 200 50
#kernel_true V4.Data.wmap35C250 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 250 50
#kernel_true V4.Data.wmap35C300 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 300 50
#kernel_true V4.Data.wmap35C350 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 350 50
#kernel_true V4.Data.wmap35C400 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 400 50
#kernel_true V4.Data.wmap35C450 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 450 50
#kernel_true V4.Data.wmap35C500 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 500 50
#kernel_true V4.Data.wmap35C550 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 550 50
#kernel_true V4.Data.wmap35C600 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 600 50
#kernel_true V4.Data.wmap35C650 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 650 25
#kernel_true V4.Data.wmap35C675 : batch (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 675 18
theorem V4.Data.wmap35 : Checked (full wr35 761287 750907) (atN hf) (project 750907 wf wy35 35) 693 := ⟨V4.Data.wmap35P,(join (join (join (verified V4.Data.wmap35C0) (join (verified V4.Data.wmap35C50) (verified V4.Data.wmap35C100))) (join (join (verified V4.Data.wmap35C150) (verified V4.Data.wmap35C200)) (join (verified V4.Data.wmap35C250) (verified V4.Data.wmap35C300)))) (join (join (join (verified V4.Data.wmap35C350) (verified V4.Data.wmap35C400)) (join (verified V4.Data.wmap35C450) (verified V4.Data.wmap35C500))) (join (join (verified V4.Data.wmap35C550) (verified V4.Data.wmap35C600)) (join (verified V4.Data.wmap35C650) (verified V4.Data.wmap35C675)))))⟩
