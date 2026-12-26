import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr114 "wr114"
#table V4.Data.wy114 "wy114" 10
#kernel_true V4.Data.wmap114P : (full wr114 761287 750907).ok
#kernel_true V4.Data.wmap114C0 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 0 50
#kernel_true V4.Data.wmap114C50 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 50 50
#kernel_true V4.Data.wmap114C100 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 100 50
#kernel_true V4.Data.wmap114C150 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 150 50
#kernel_true V4.Data.wmap114C200 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 200 50
#kernel_true V4.Data.wmap114C250 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 250 50
#kernel_true V4.Data.wmap114C300 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 300 50
#kernel_true V4.Data.wmap114C350 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 350 50
#kernel_true V4.Data.wmap114C400 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 400 50
#kernel_true V4.Data.wmap114C450 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 450 50
#kernel_true V4.Data.wmap114C500 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 500 50
#kernel_true V4.Data.wmap114C550 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 550 50
#kernel_true V4.Data.wmap114C600 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 600 50
#kernel_true V4.Data.wmap114C650 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 650 25
#kernel_true V4.Data.wmap114C675 : batch (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 675 18
theorem V4.Data.wmap114 : Checked (full wr114 761287 750907) (atN hf) (project 750907 wf wy114 114) 693 := ⟨V4.Data.wmap114P,(join (join (join (verified V4.Data.wmap114C0) (join (verified V4.Data.wmap114C50) (verified V4.Data.wmap114C100))) (join (join (verified V4.Data.wmap114C150) (verified V4.Data.wmap114C200)) (join (verified V4.Data.wmap114C250) (verified V4.Data.wmap114C300)))) (join (join (join (verified V4.Data.wmap114C350) (verified V4.Data.wmap114C400)) (join (verified V4.Data.wmap114C450) (verified V4.Data.wmap114C500))) (join (join (verified V4.Data.wmap114C550) (verified V4.Data.wmap114C600)) (join (verified V4.Data.wmap114C650) (verified V4.Data.wmap114C675)))))⟩
