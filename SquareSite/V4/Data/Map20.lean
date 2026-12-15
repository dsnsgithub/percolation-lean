import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr20 "wr20"
#table V4.Data.wy20 "wy20" 10
#kernel_true V4.Data.wmap20P : (full wr20 761287 750907).ok
#kernel_true V4.Data.wmap20C0 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 0 50
#kernel_true V4.Data.wmap20C50 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 50 50
#kernel_true V4.Data.wmap20C100 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 100 50
#kernel_true V4.Data.wmap20C150 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 150 50
#kernel_true V4.Data.wmap20C200 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 200 50
#kernel_true V4.Data.wmap20C250 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 250 50
#kernel_true V4.Data.wmap20C300 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 300 50
#kernel_true V4.Data.wmap20C350 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 350 50
#kernel_true V4.Data.wmap20C400 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 400 50
#kernel_true V4.Data.wmap20C450 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 450 50
#kernel_true V4.Data.wmap20C500 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 500 50
#kernel_true V4.Data.wmap20C550 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 550 50
#kernel_true V4.Data.wmap20C600 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 600 50
#kernel_true V4.Data.wmap20C650 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 650 25
#kernel_true V4.Data.wmap20C675 : batch (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 675 18
theorem V4.Data.wmap20 : Checked (full wr20 761287 750907) (atN hf) (project 750907 wf wy20 20) 693 := ⟨V4.Data.wmap20P,(join (join (join (verified V4.Data.wmap20C0) (join (verified V4.Data.wmap20C50) (verified V4.Data.wmap20C100))) (join (join (verified V4.Data.wmap20C150) (verified V4.Data.wmap20C200)) (join (verified V4.Data.wmap20C250) (verified V4.Data.wmap20C300)))) (join (join (join (verified V4.Data.wmap20C350) (verified V4.Data.wmap20C400)) (join (verified V4.Data.wmap20C450) (verified V4.Data.wmap20C500))) (join (join (verified V4.Data.wmap20C550) (verified V4.Data.wmap20C600)) (join (verified V4.Data.wmap20C650) (verified V4.Data.wmap20C675)))))⟩
