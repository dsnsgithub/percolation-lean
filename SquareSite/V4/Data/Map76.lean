import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr76 "wr76"
#table V4.Data.wy76 "wy76" 10
#kernel_true V4.Data.wmap76P : (full wr76 761287 750907).ok
#kernel_true V4.Data.wmap76C0 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 0 50
#kernel_true V4.Data.wmap76C50 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 50 50
#kernel_true V4.Data.wmap76C100 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 100 50
#kernel_true V4.Data.wmap76C150 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 150 50
#kernel_true V4.Data.wmap76C200 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 200 50
#kernel_true V4.Data.wmap76C250 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 250 50
#kernel_true V4.Data.wmap76C300 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 300 50
#kernel_true V4.Data.wmap76C350 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 350 50
#kernel_true V4.Data.wmap76C400 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 400 50
#kernel_true V4.Data.wmap76C450 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 450 50
#kernel_true V4.Data.wmap76C500 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 500 50
#kernel_true V4.Data.wmap76C550 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 550 50
#kernel_true V4.Data.wmap76C600 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 600 50
#kernel_true V4.Data.wmap76C650 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 650 25
#kernel_true V4.Data.wmap76C675 : batch (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 675 18
theorem V4.Data.wmap76 : Checked (full wr76 761287 750907) (atN hf) (project 750907 wf wy76 76) 693 := ⟨V4.Data.wmap76P,(join (join (join (verified V4.Data.wmap76C0) (join (verified V4.Data.wmap76C50) (verified V4.Data.wmap76C100))) (join (join (verified V4.Data.wmap76C150) (verified V4.Data.wmap76C200)) (join (verified V4.Data.wmap76C250) (verified V4.Data.wmap76C300)))) (join (join (join (verified V4.Data.wmap76C350) (verified V4.Data.wmap76C400)) (join (verified V4.Data.wmap76C450) (verified V4.Data.wmap76C500))) (join (join (verified V4.Data.wmap76C550) (verified V4.Data.wmap76C600)) (join (verified V4.Data.wmap76C650) (verified V4.Data.wmap76C675)))))⟩
