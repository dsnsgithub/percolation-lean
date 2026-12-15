import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr64 "wr64"
#table V4.Data.wy64 "wy64" 10
#kernel_true V4.Data.wmap64P : (full wr64 761287 750907).ok
#kernel_true V4.Data.wmap64C0 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 0 50
#kernel_true V4.Data.wmap64C50 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 50 50
#kernel_true V4.Data.wmap64C100 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 100 50
#kernel_true V4.Data.wmap64C150 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 150 50
#kernel_true V4.Data.wmap64C200 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 200 50
#kernel_true V4.Data.wmap64C250 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 250 50
#kernel_true V4.Data.wmap64C300 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 300 50
#kernel_true V4.Data.wmap64C350 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 350 50
#kernel_true V4.Data.wmap64C400 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 400 50
#kernel_true V4.Data.wmap64C450 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 450 50
#kernel_true V4.Data.wmap64C500 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 500 50
#kernel_true V4.Data.wmap64C550 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 550 50
#kernel_true V4.Data.wmap64C600 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 600 50
#kernel_true V4.Data.wmap64C650 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 650 25
#kernel_true V4.Data.wmap64C675 : batch (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 675 18
theorem V4.Data.wmap64 : Checked (full wr64 761287 750907) (atN hf) (project 750907 wf wy64 64) 693 := ⟨V4.Data.wmap64P,(join (join (join (verified V4.Data.wmap64C0) (join (verified V4.Data.wmap64C50) (verified V4.Data.wmap64C100))) (join (join (verified V4.Data.wmap64C150) (verified V4.Data.wmap64C200)) (join (verified V4.Data.wmap64C250) (verified V4.Data.wmap64C300)))) (join (join (join (verified V4.Data.wmap64C350) (verified V4.Data.wmap64C400)) (join (verified V4.Data.wmap64C450) (verified V4.Data.wmap64C500))) (join (join (verified V4.Data.wmap64C550) (verified V4.Data.wmap64C600)) (join (verified V4.Data.wmap64C650) (verified V4.Data.wmap64C675)))))⟩
