import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr121 "wr121"
#table V4.Data.wy121 "wy121" 10
#kernel_true V4.Data.wmap121P : (full wr121 761287 750907).ok
#kernel_true V4.Data.wmap121C0 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 0 50
#kernel_true V4.Data.wmap121C50 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 50 50
#kernel_true V4.Data.wmap121C100 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 100 50
#kernel_true V4.Data.wmap121C150 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 150 50
#kernel_true V4.Data.wmap121C200 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 200 50
#kernel_true V4.Data.wmap121C250 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 250 50
#kernel_true V4.Data.wmap121C300 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 300 50
#kernel_true V4.Data.wmap121C350 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 350 50
#kernel_true V4.Data.wmap121C400 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 400 50
#kernel_true V4.Data.wmap121C450 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 450 50
#kernel_true V4.Data.wmap121C500 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 500 50
#kernel_true V4.Data.wmap121C550 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 550 50
#kernel_true V4.Data.wmap121C600 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 600 50
#kernel_true V4.Data.wmap121C650 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 650 25
#kernel_true V4.Data.wmap121C675 : batch (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 675 18
theorem V4.Data.wmap121 : Checked (full wr121 761287 750907) (atN hf) (project 750907 wf wy121 121) 693 := ⟨V4.Data.wmap121P,(join (join (join (verified V4.Data.wmap121C0) (join (verified V4.Data.wmap121C50) (verified V4.Data.wmap121C100))) (join (join (verified V4.Data.wmap121C150) (verified V4.Data.wmap121C200)) (join (verified V4.Data.wmap121C250) (verified V4.Data.wmap121C300)))) (join (join (join (verified V4.Data.wmap121C350) (verified V4.Data.wmap121C400)) (join (verified V4.Data.wmap121C450) (verified V4.Data.wmap121C500))) (join (join (verified V4.Data.wmap121C550) (verified V4.Data.wmap121C600)) (join (verified V4.Data.wmap121C650) (verified V4.Data.wmap121C675)))))⟩
