import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr122 "wr122"
#table V4.Data.wy122 "wy122" 10
#kernel_true V4.Data.wmap122P : (full wr122 761287 750907).ok
#kernel_true V4.Data.wmap122C0 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 0 50
#kernel_true V4.Data.wmap122C50 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 50 50
#kernel_true V4.Data.wmap122C100 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 100 50
#kernel_true V4.Data.wmap122C150 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 150 50
#kernel_true V4.Data.wmap122C200 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 200 50
#kernel_true V4.Data.wmap122C250 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 250 50
#kernel_true V4.Data.wmap122C300 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 300 50
#kernel_true V4.Data.wmap122C350 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 350 50
#kernel_true V4.Data.wmap122C400 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 400 50
#kernel_true V4.Data.wmap122C450 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 450 50
#kernel_true V4.Data.wmap122C500 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 500 50
#kernel_true V4.Data.wmap122C550 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 550 50
#kernel_true V4.Data.wmap122C600 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 600 50
#kernel_true V4.Data.wmap122C650 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 650 25
#kernel_true V4.Data.wmap122C675 : batch (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 675 18
theorem V4.Data.wmap122 : Checked (full wr122 761287 750907) (atN hf) (project 750907 wf wy122 122) 693 := ⟨V4.Data.wmap122P,(join (join (join (verified V4.Data.wmap122C0) (join (verified V4.Data.wmap122C50) (verified V4.Data.wmap122C100))) (join (join (verified V4.Data.wmap122C150) (verified V4.Data.wmap122C200)) (join (verified V4.Data.wmap122C250) (verified V4.Data.wmap122C300)))) (join (join (join (verified V4.Data.wmap122C350) (verified V4.Data.wmap122C400)) (join (verified V4.Data.wmap122C450) (verified V4.Data.wmap122C500))) (join (join (verified V4.Data.wmap122C550) (verified V4.Data.wmap122C600)) (join (verified V4.Data.wmap122C650) (verified V4.Data.wmap122C675)))))⟩
