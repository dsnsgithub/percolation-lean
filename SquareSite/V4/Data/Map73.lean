import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr73 "wr73"
#table V4.Data.wy73 "wy73" 10
#kernel_true V4.Data.wmap73P : (full wr73 761287 750907).ok
#kernel_true V4.Data.wmap73C0 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 0 50
#kernel_true V4.Data.wmap73C50 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 50 50
#kernel_true V4.Data.wmap73C100 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 100 50
#kernel_true V4.Data.wmap73C150 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 150 50
#kernel_true V4.Data.wmap73C200 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 200 50
#kernel_true V4.Data.wmap73C250 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 250 50
#kernel_true V4.Data.wmap73C300 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 300 50
#kernel_true V4.Data.wmap73C350 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 350 50
#kernel_true V4.Data.wmap73C400 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 400 50
#kernel_true V4.Data.wmap73C450 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 450 50
#kernel_true V4.Data.wmap73C500 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 500 50
#kernel_true V4.Data.wmap73C550 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 550 50
#kernel_true V4.Data.wmap73C600 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 600 50
#kernel_true V4.Data.wmap73C650 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 650 25
#kernel_true V4.Data.wmap73C675 : batch (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 675 18
theorem V4.Data.wmap73 : Checked (full wr73 761287 750907) (atN hf) (project 750907 wf wy73 73) 693 := ⟨V4.Data.wmap73P,(join (join (join (verified V4.Data.wmap73C0) (join (verified V4.Data.wmap73C50) (verified V4.Data.wmap73C100))) (join (join (verified V4.Data.wmap73C150) (verified V4.Data.wmap73C200)) (join (verified V4.Data.wmap73C250) (verified V4.Data.wmap73C300)))) (join (join (join (verified V4.Data.wmap73C350) (verified V4.Data.wmap73C400)) (join (verified V4.Data.wmap73C450) (verified V4.Data.wmap73C500))) (join (join (verified V4.Data.wmap73C550) (verified V4.Data.wmap73C600)) (join (verified V4.Data.wmap73C650) (verified V4.Data.wmap73C675)))))⟩
