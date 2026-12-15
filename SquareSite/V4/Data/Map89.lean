import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr89 "wr89"
#table V4.Data.wy89 "wy89" 10
#kernel_true V4.Data.wmap89P : (full wr89 761287 750907).ok
#kernel_true V4.Data.wmap89C0 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 0 50
#kernel_true V4.Data.wmap89C50 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 50 50
#kernel_true V4.Data.wmap89C100 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 100 50
#kernel_true V4.Data.wmap89C150 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 150 50
#kernel_true V4.Data.wmap89C200 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 200 50
#kernel_true V4.Data.wmap89C250 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 250 50
#kernel_true V4.Data.wmap89C300 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 300 50
#kernel_true V4.Data.wmap89C350 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 350 50
#kernel_true V4.Data.wmap89C400 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 400 50
#kernel_true V4.Data.wmap89C450 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 450 50
#kernel_true V4.Data.wmap89C500 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 500 50
#kernel_true V4.Data.wmap89C550 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 550 50
#kernel_true V4.Data.wmap89C600 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 600 50
#kernel_true V4.Data.wmap89C650 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 650 25
#kernel_true V4.Data.wmap89C675 : batch (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 675 18
theorem V4.Data.wmap89 : Checked (full wr89 761287 750907) (atN hf) (project 750907 wf wy89 89) 693 := ⟨V4.Data.wmap89P,(join (join (join (verified V4.Data.wmap89C0) (join (verified V4.Data.wmap89C50) (verified V4.Data.wmap89C100))) (join (join (verified V4.Data.wmap89C150) (verified V4.Data.wmap89C200)) (join (verified V4.Data.wmap89C250) (verified V4.Data.wmap89C300)))) (join (join (join (verified V4.Data.wmap89C350) (verified V4.Data.wmap89C400)) (join (verified V4.Data.wmap89C450) (verified V4.Data.wmap89C500))) (join (join (verified V4.Data.wmap89C550) (verified V4.Data.wmap89C600)) (join (verified V4.Data.wmap89C650) (verified V4.Data.wmap89C675)))))⟩
