import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr77 "wr77"
#table V4.Data.wy77 "wy77" 10
#kernel_true V4.Data.wmap77P : (full wr77 761287 750907).ok
#kernel_true V4.Data.wmap77C0 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 0 50
#kernel_true V4.Data.wmap77C50 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 50 50
#kernel_true V4.Data.wmap77C100 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 100 50
#kernel_true V4.Data.wmap77C150 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 150 50
#kernel_true V4.Data.wmap77C200 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 200 50
#kernel_true V4.Data.wmap77C250 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 250 50
#kernel_true V4.Data.wmap77C300 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 300 50
#kernel_true V4.Data.wmap77C350 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 350 50
#kernel_true V4.Data.wmap77C400 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 400 50
#kernel_true V4.Data.wmap77C450 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 450 50
#kernel_true V4.Data.wmap77C500 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 500 50
#kernel_true V4.Data.wmap77C550 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 550 50
#kernel_true V4.Data.wmap77C600 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 600 50
#kernel_true V4.Data.wmap77C650 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 650 25
#kernel_true V4.Data.wmap77C675 : batch (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 675 18
theorem V4.Data.wmap77 : Checked (full wr77 761287 750907) (atN hf) (project 750907 wf wy77 77) 693 := ⟨V4.Data.wmap77P,(join (join (join (verified V4.Data.wmap77C0) (join (verified V4.Data.wmap77C50) (verified V4.Data.wmap77C100))) (join (join (verified V4.Data.wmap77C150) (verified V4.Data.wmap77C200)) (join (verified V4.Data.wmap77C250) (verified V4.Data.wmap77C300)))) (join (join (join (verified V4.Data.wmap77C350) (verified V4.Data.wmap77C400)) (join (verified V4.Data.wmap77C450) (verified V4.Data.wmap77C500))) (join (join (verified V4.Data.wmap77C550) (verified V4.Data.wmap77C600)) (join (verified V4.Data.wmap77C650) (verified V4.Data.wmap77C675)))))⟩
