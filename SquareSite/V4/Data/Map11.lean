import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr11 "wr11"
#table V4.Data.wy11 "wy11" 10
#kernel_true V4.Data.wmap11P : (full wr11 761287 750907).ok
#kernel_true V4.Data.wmap11C0 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 0 50
#kernel_true V4.Data.wmap11C50 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 50 50
#kernel_true V4.Data.wmap11C100 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 100 50
#kernel_true V4.Data.wmap11C150 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 150 50
#kernel_true V4.Data.wmap11C200 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 200 50
#kernel_true V4.Data.wmap11C250 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 250 50
#kernel_true V4.Data.wmap11C300 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 300 50
#kernel_true V4.Data.wmap11C350 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 350 50
#kernel_true V4.Data.wmap11C400 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 400 50
#kernel_true V4.Data.wmap11C450 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 450 50
#kernel_true V4.Data.wmap11C500 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 500 50
#kernel_true V4.Data.wmap11C550 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 550 50
#kernel_true V4.Data.wmap11C600 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 600 50
#kernel_true V4.Data.wmap11C650 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 650 25
#kernel_true V4.Data.wmap11C675 : batch (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 675 18
theorem V4.Data.wmap11 : Checked (full wr11 761287 750907) (atN hf) (project 750907 wf wy11 11) 693 := ⟨V4.Data.wmap11P,(join (join (join (verified V4.Data.wmap11C0) (join (verified V4.Data.wmap11C50) (verified V4.Data.wmap11C100))) (join (join (verified V4.Data.wmap11C150) (verified V4.Data.wmap11C200)) (join (verified V4.Data.wmap11C250) (verified V4.Data.wmap11C300)))) (join (join (join (verified V4.Data.wmap11C350) (verified V4.Data.wmap11C400)) (join (verified V4.Data.wmap11C450) (verified V4.Data.wmap11C500))) (join (join (verified V4.Data.wmap11C550) (verified V4.Data.wmap11C600)) (join (verified V4.Data.wmap11C650) (verified V4.Data.wmap11C675)))))⟩
