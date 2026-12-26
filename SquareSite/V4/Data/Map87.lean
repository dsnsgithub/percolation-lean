import SquareSite.V4.Data.Graph
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Net V4.Route V4.Data
#plan V4.Data.wr87 "wr87"
#table V4.Data.wy87 "wy87" 10
#kernel_true V4.Data.wmap87P : (full wr87 761287 750907).ok
#kernel_true V4.Data.wmap87C0 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 0 50
#kernel_true V4.Data.wmap87C50 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 50 50
#kernel_true V4.Data.wmap87C100 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 100 50
#kernel_true V4.Data.wmap87C150 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 150 50
#kernel_true V4.Data.wmap87C200 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 200 50
#kernel_true V4.Data.wmap87C250 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 250 50
#kernel_true V4.Data.wmap87C300 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 300 50
#kernel_true V4.Data.wmap87C350 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 350 50
#kernel_true V4.Data.wmap87C400 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 400 50
#kernel_true V4.Data.wmap87C450 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 450 50
#kernel_true V4.Data.wmap87C500 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 500 50
#kernel_true V4.Data.wmap87C550 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 550 50
#kernel_true V4.Data.wmap87C600 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 600 50
#kernel_true V4.Data.wmap87C650 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 650 25
#kernel_true V4.Data.wmap87C675 : batch (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 675 18
theorem V4.Data.wmap87 : Checked (full wr87 761287 750907) (atN hf) (project 750907 wf wy87 87) 693 := ⟨V4.Data.wmap87P,(join (join (join (verified V4.Data.wmap87C0) (join (verified V4.Data.wmap87C50) (verified V4.Data.wmap87C100))) (join (join (verified V4.Data.wmap87C150) (verified V4.Data.wmap87C200)) (join (verified V4.Data.wmap87C250) (verified V4.Data.wmap87C300)))) (join (join (join (verified V4.Data.wmap87C350) (verified V4.Data.wmap87C400)) (join (verified V4.Data.wmap87C450) (verified V4.Data.wmap87C500))) (join (join (verified V4.Data.wmap87C550) (verified V4.Data.wmap87C600)) (join (verified V4.Data.wmap87C650) (verified V4.Data.wmap87C675)))))⟩
