import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr116 "wr116"
#table V4.Data.wy116 "wy116" 10
#kernel_true V4.Data.wmap116P : (full wr116 761287 750907).ok
#kernel_true V4.Data.wmap116C0 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 0 50
#kernel_true V4.Data.wmap116C50 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 50 50
#kernel_true V4.Data.wmap116C100 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 100 50
#kernel_true V4.Data.wmap116C150 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 150 50
#kernel_true V4.Data.wmap116C200 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 200 50
#kernel_true V4.Data.wmap116C250 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 250 50
#kernel_true V4.Data.wmap116C300 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 300 50
#kernel_true V4.Data.wmap116C350 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 350 50
#kernel_true V4.Data.wmap116C400 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 400 50
#kernel_true V4.Data.wmap116C450 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 450 50
#kernel_true V4.Data.wmap116C500 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 500 50
#kernel_true V4.Data.wmap116C550 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 550 50
#kernel_true V4.Data.wmap116C600 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 600 50
#kernel_true V4.Data.wmap116C650 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 650 25
#kernel_true V4.Data.wmap116C675 : batch (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 675 18
theorem V4.Data.wmap116 : Checked (full wr116 761287 750907) (atN hf) (project 750907 wf wy116 116) 693 := ⟨V4.Data.wmap116P,(join (join (join (verified V4.Data.wmap116C0) (join (verified V4.Data.wmap116C50) (verified V4.Data.wmap116C100))) (join (join (verified V4.Data.wmap116C150) (verified V4.Data.wmap116C200)) (join (verified V4.Data.wmap116C250) (verified V4.Data.wmap116C300)))) (join (join (join (verified V4.Data.wmap116C350) (verified V4.Data.wmap116C400)) (join (verified V4.Data.wmap116C450) (verified V4.Data.wmap116C500))) (join (join (verified V4.Data.wmap116C550) (verified V4.Data.wmap116C600)) (join (verified V4.Data.wmap116C650) (verified V4.Data.wmap116C675)))))⟩
