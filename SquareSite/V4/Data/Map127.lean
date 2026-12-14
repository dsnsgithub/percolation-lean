import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr127 "wr127"
#table V4.Data.wy127 "wy127" 10
#kernel_true V4.Data.wmap127P : (full wr127 761287 750907).ok
#kernel_true V4.Data.wmap127C0 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 0 50
#kernel_true V4.Data.wmap127C50 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 50 50
#kernel_true V4.Data.wmap127C100 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 100 50
#kernel_true V4.Data.wmap127C150 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 150 50
#kernel_true V4.Data.wmap127C200 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 200 50
#kernel_true V4.Data.wmap127C250 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 250 50
#kernel_true V4.Data.wmap127C300 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 300 50
#kernel_true V4.Data.wmap127C350 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 350 50
#kernel_true V4.Data.wmap127C400 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 400 50
#kernel_true V4.Data.wmap127C450 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 450 50
#kernel_true V4.Data.wmap127C500 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 500 50
#kernel_true V4.Data.wmap127C550 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 550 50
#kernel_true V4.Data.wmap127C600 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 600 50
#kernel_true V4.Data.wmap127C650 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 650 25
#kernel_true V4.Data.wmap127C675 : batch (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 675 18
theorem V4.Data.wmap127 : Checked (full wr127 761287 750907) (atN hf) (project 750907 wf wy127 127) 693 := ⟨V4.Data.wmap127P,(join (join (join (verified V4.Data.wmap127C0) (join (verified V4.Data.wmap127C50) (verified V4.Data.wmap127C100))) (join (join (verified V4.Data.wmap127C150) (verified V4.Data.wmap127C200)) (join (verified V4.Data.wmap127C250) (verified V4.Data.wmap127C300)))) (join (join (join (verified V4.Data.wmap127C350) (verified V4.Data.wmap127C400)) (join (verified V4.Data.wmap127C450) (verified V4.Data.wmap127C500))) (join (join (verified V4.Data.wmap127C550) (verified V4.Data.wmap127C600)) (join (verified V4.Data.wmap127C650) (verified V4.Data.wmap127C675)))))⟩
