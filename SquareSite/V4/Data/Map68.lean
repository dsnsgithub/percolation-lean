import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr68 "wr68"
#table V4.Data.wy68 "wy68" 10
#kernel_true V4.Data.wmap68P : (full wr68 761287 750907).ok
#kernel_true V4.Data.wmap68C0 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 0 50
#kernel_true V4.Data.wmap68C50 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 50 50
#kernel_true V4.Data.wmap68C100 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 100 50
#kernel_true V4.Data.wmap68C150 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 150 50
#kernel_true V4.Data.wmap68C200 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 200 50
#kernel_true V4.Data.wmap68C250 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 250 50
#kernel_true V4.Data.wmap68C300 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 300 50
#kernel_true V4.Data.wmap68C350 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 350 50
#kernel_true V4.Data.wmap68C400 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 400 50
#kernel_true V4.Data.wmap68C450 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 450 50
#kernel_true V4.Data.wmap68C500 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 500 50
#kernel_true V4.Data.wmap68C550 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 550 50
#kernel_true V4.Data.wmap68C600 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 600 50
#kernel_true V4.Data.wmap68C650 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 650 25
#kernel_true V4.Data.wmap68C675 : batch (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 675 18
theorem V4.Data.wmap68 : Checked (full wr68 761287 750907) (atN hf) (project 750907 wf wy68 68) 693 := ⟨V4.Data.wmap68P,(join (join (join (verified V4.Data.wmap68C0) (join (verified V4.Data.wmap68C50) (verified V4.Data.wmap68C100))) (join (join (verified V4.Data.wmap68C150) (verified V4.Data.wmap68C200)) (join (verified V4.Data.wmap68C250) (verified V4.Data.wmap68C300)))) (join (join (join (verified V4.Data.wmap68C350) (verified V4.Data.wmap68C400)) (join (verified V4.Data.wmap68C450) (verified V4.Data.wmap68C500))) (join (join (verified V4.Data.wmap68C550) (verified V4.Data.wmap68C600)) (join (verified V4.Data.wmap68C650) (verified V4.Data.wmap68C675)))))⟩
