import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr126 "wr126"
#table V4.Data.wy126 "wy126" 10
#kernel_true V4.Data.wmap126P : (full wr126 761287 750907).ok
#kernel_true V4.Data.wmap126C0 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 0 50
#kernel_true V4.Data.wmap126C50 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 50 50
#kernel_true V4.Data.wmap126C100 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 100 50
#kernel_true V4.Data.wmap126C150 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 150 50
#kernel_true V4.Data.wmap126C200 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 200 50
#kernel_true V4.Data.wmap126C250 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 250 50
#kernel_true V4.Data.wmap126C300 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 300 50
#kernel_true V4.Data.wmap126C350 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 350 50
#kernel_true V4.Data.wmap126C400 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 400 50
#kernel_true V4.Data.wmap126C450 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 450 50
#kernel_true V4.Data.wmap126C500 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 500 50
#kernel_true V4.Data.wmap126C550 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 550 50
#kernel_true V4.Data.wmap126C600 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 600 50
#kernel_true V4.Data.wmap126C650 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 650 25
#kernel_true V4.Data.wmap126C675 : batch (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 675 18
theorem V4.Data.wmap126 : Checked (full wr126 761287 750907) (atN hf) (project 750907 wf wy126 126) 693 := ⟨V4.Data.wmap126P,(join (join (join (verified V4.Data.wmap126C0) (join (verified V4.Data.wmap126C50) (verified V4.Data.wmap126C100))) (join (join (verified V4.Data.wmap126C150) (verified V4.Data.wmap126C200)) (join (verified V4.Data.wmap126C250) (verified V4.Data.wmap126C300)))) (join (join (join (verified V4.Data.wmap126C350) (verified V4.Data.wmap126C400)) (join (verified V4.Data.wmap126C450) (verified V4.Data.wmap126C500))) (join (join (verified V4.Data.wmap126C550) (verified V4.Data.wmap126C600)) (join (verified V4.Data.wmap126C650) (verified V4.Data.wmap126C675)))))⟩
