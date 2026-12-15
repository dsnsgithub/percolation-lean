import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr110 "wr110"
#table V4.Data.wy110 "wy110" 10
#kernel_true V4.Data.wmap110P : (full wr110 761287 750907).ok
#kernel_true V4.Data.wmap110C0 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 0 50
#kernel_true V4.Data.wmap110C50 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 50 50
#kernel_true V4.Data.wmap110C100 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 100 50
#kernel_true V4.Data.wmap110C150 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 150 50
#kernel_true V4.Data.wmap110C200 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 200 50
#kernel_true V4.Data.wmap110C250 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 250 50
#kernel_true V4.Data.wmap110C300 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 300 50
#kernel_true V4.Data.wmap110C350 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 350 50
#kernel_true V4.Data.wmap110C400 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 400 50
#kernel_true V4.Data.wmap110C450 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 450 50
#kernel_true V4.Data.wmap110C500 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 500 50
#kernel_true V4.Data.wmap110C550 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 550 50
#kernel_true V4.Data.wmap110C600 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 600 50
#kernel_true V4.Data.wmap110C650 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 650 25
#kernel_true V4.Data.wmap110C675 : batch (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 675 18
theorem V4.Data.wmap110 : Checked (full wr110 761287 750907) (atN hf) (project 750907 wf wy110 110) 693 := ⟨V4.Data.wmap110P,(join (join (join (verified V4.Data.wmap110C0) (join (verified V4.Data.wmap110C50) (verified V4.Data.wmap110C100))) (join (join (verified V4.Data.wmap110C150) (verified V4.Data.wmap110C200)) (join (verified V4.Data.wmap110C250) (verified V4.Data.wmap110C300)))) (join (join (join (verified V4.Data.wmap110C350) (verified V4.Data.wmap110C400)) (join (verified V4.Data.wmap110C450) (verified V4.Data.wmap110C500))) (join (join (verified V4.Data.wmap110C550) (verified V4.Data.wmap110C600)) (join (verified V4.Data.wmap110C650) (verified V4.Data.wmap110C675)))))⟩
