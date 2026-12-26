import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr104 "wr104"
#table V4.Data.wy104 "wy104" 10
#kernel_true V4.Data.wmap104P : (full wr104 761287 750907).ok
#kernel_true V4.Data.wmap104C0 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 0 50
#kernel_true V4.Data.wmap104C50 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 50 50
#kernel_true V4.Data.wmap104C100 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 100 50
#kernel_true V4.Data.wmap104C150 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 150 50
#kernel_true V4.Data.wmap104C200 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 200 50
#kernel_true V4.Data.wmap104C250 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 250 50
#kernel_true V4.Data.wmap104C300 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 300 50
#kernel_true V4.Data.wmap104C350 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 350 50
#kernel_true V4.Data.wmap104C400 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 400 50
#kernel_true V4.Data.wmap104C450 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 450 50
#kernel_true V4.Data.wmap104C500 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 500 50
#kernel_true V4.Data.wmap104C550 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 550 50
#kernel_true V4.Data.wmap104C600 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 600 50
#kernel_true V4.Data.wmap104C650 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 650 25
#kernel_true V4.Data.wmap104C675 : batch (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 675 18
theorem V4.Data.wmap104 : Checked (full wr104 761287 750907) (atN hf) (project 750907 wf wy104 104) 693 := ⟨V4.Data.wmap104P,(join (join (join (verified V4.Data.wmap104C0) (join (verified V4.Data.wmap104C50) (verified V4.Data.wmap104C100))) (join (join (verified V4.Data.wmap104C150) (verified V4.Data.wmap104C200)) (join (verified V4.Data.wmap104C250) (verified V4.Data.wmap104C300)))) (join (join (join (verified V4.Data.wmap104C350) (verified V4.Data.wmap104C400)) (join (verified V4.Data.wmap104C450) (verified V4.Data.wmap104C500))) (join (join (verified V4.Data.wmap104C550) (verified V4.Data.wmap104C600)) (join (verified V4.Data.wmap104C650) (verified V4.Data.wmap104C675)))))⟩
