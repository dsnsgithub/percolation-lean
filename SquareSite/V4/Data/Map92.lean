import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr92 "wr92"
#table V4.Data.wy92 "wy92" 10
#kernel_true V4.Data.wmap92P : (full wr92 761287 750907).ok
#kernel_true V4.Data.wmap92C0 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 0 50
#kernel_true V4.Data.wmap92C50 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 50 50
#kernel_true V4.Data.wmap92C100 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 100 50
#kernel_true V4.Data.wmap92C150 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 150 50
#kernel_true V4.Data.wmap92C200 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 200 50
#kernel_true V4.Data.wmap92C250 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 250 50
#kernel_true V4.Data.wmap92C300 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 300 50
#kernel_true V4.Data.wmap92C350 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 350 50
#kernel_true V4.Data.wmap92C400 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 400 50
#kernel_true V4.Data.wmap92C450 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 450 50
#kernel_true V4.Data.wmap92C500 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 500 50
#kernel_true V4.Data.wmap92C550 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 550 50
#kernel_true V4.Data.wmap92C600 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 600 50
#kernel_true V4.Data.wmap92C650 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 650 25
#kernel_true V4.Data.wmap92C675 : batch (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 675 18
theorem V4.Data.wmap92 : Checked (full wr92 761287 750907) (atN hf) (project 750907 wf wy92 92) 693 := ⟨V4.Data.wmap92P,(join (join (join (verified V4.Data.wmap92C0) (join (verified V4.Data.wmap92C50) (verified V4.Data.wmap92C100))) (join (join (verified V4.Data.wmap92C150) (verified V4.Data.wmap92C200)) (join (verified V4.Data.wmap92C250) (verified V4.Data.wmap92C300)))) (join (join (join (verified V4.Data.wmap92C350) (verified V4.Data.wmap92C400)) (join (verified V4.Data.wmap92C450) (verified V4.Data.wmap92C500))) (join (join (verified V4.Data.wmap92C550) (verified V4.Data.wmap92C600)) (join (verified V4.Data.wmap92C650) (verified V4.Data.wmap92C675)))))⟩
