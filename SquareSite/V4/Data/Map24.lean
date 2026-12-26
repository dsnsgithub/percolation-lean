import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr24 "wr24"
#table V4.Data.wy24 "wy24" 10
#kernel_true V4.Data.wmap24P : (full wr24 761287 750907).ok
#kernel_true V4.Data.wmap24C0 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 0 50
#kernel_true V4.Data.wmap24C50 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 50 50
#kernel_true V4.Data.wmap24C100 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 100 50
#kernel_true V4.Data.wmap24C150 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 150 50
#kernel_true V4.Data.wmap24C200 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 200 50
#kernel_true V4.Data.wmap24C250 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 250 50
#kernel_true V4.Data.wmap24C300 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 300 50
#kernel_true V4.Data.wmap24C350 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 350 50
#kernel_true V4.Data.wmap24C400 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 400 50
#kernel_true V4.Data.wmap24C450 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 450 50
#kernel_true V4.Data.wmap24C500 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 500 50
#kernel_true V4.Data.wmap24C550 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 550 50
#kernel_true V4.Data.wmap24C600 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 600 50
#kernel_true V4.Data.wmap24C650 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 650 25
#kernel_true V4.Data.wmap24C675 : batch (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 675 18
theorem V4.Data.wmap24 : Checked (full wr24 761287 750907) (atN hf) (project 750907 wf wy24 24) 693 := ⟨V4.Data.wmap24P,(join (join (join (verified V4.Data.wmap24C0) (join (verified V4.Data.wmap24C50) (verified V4.Data.wmap24C100))) (join (join (verified V4.Data.wmap24C150) (verified V4.Data.wmap24C200)) (join (verified V4.Data.wmap24C250) (verified V4.Data.wmap24C300)))) (join (join (join (verified V4.Data.wmap24C350) (verified V4.Data.wmap24C400)) (join (verified V4.Data.wmap24C450) (verified V4.Data.wmap24C500))) (join (join (verified V4.Data.wmap24C550) (verified V4.Data.wmap24C600)) (join (verified V4.Data.wmap24C650) (verified V4.Data.wmap24C675)))))⟩
