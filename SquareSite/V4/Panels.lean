import SquareSite.V4.LocalProof
import SquareSite.V4.Reduction
import SquareSite.V4.Data.Crosswalk
import SquareSite.V4.Data.Capped
import SquareSite.V4.Data.Programs
import SquareSite.V4.Data.HPrograms
import SquareSite.V4.Data.Price0
import SquareSite.V4.Data.Price1
import SquareSite.V4.Data.Price2
import SquareSite.V4.Data.Price3
import SquareSite.V4.Data.Price4
import SquareSite.V4.Data.Price5
import SquareSite.V4.Data.Price6
import SquareSite.V4.Data.Price7
import SquareSite.V4.Data.Price8
import SquareSite.V4.Data.Price9
import SquareSite.V4.Data.Price10
import SquareSite.V4.Data.Price11
import SquareSite.V4.Data.Price12
import SquareSite.V4.Data.Price13
import SquareSite.V4.Data.Price14

namespace V4.Data
open Net Front Packed
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12288

structure Approved : Prop where
  coverage : Tiled (Net.atN wf)
  claims : Claims book allH (atC ct)
  prices : Prices book allP addresses

theorem Approved.segment (a : Approved) (k : Step) (s : ℕ) (hs : s<58) (hk : k.Valid)
    (ok : conforms k (Nat.ble s 40) (allM (ord s true)) (allM (ord s false)) (allQ s) = true) :
    Pass (driftSign s) k.path := by
  rw [conforms,Bool.and_eq_true,Bool.and_eq_true] at ok
  intro z hz i j _ _
  have small := labels_small lookup_ok pairBills a.claims cap
  have edge := exact_prices lookup_ok pairBills a.claims cap allH_ok hk hs ok.2 hz
  have w := bill_windows lookup_ok allMaps a.prices cap allP_ok hk hs
    (fun b => by cases b;exact ok.1.2;exact ok.1.1) hz
  let r : Rules := ⟨i,j,dy0,wf,book,k,s,z,hz,hs,hk,lookup_ok,cap,empty,small,edge,w,a.coverage⟩
  exact r.local_test

theorem Approved.low (a : Approved) : l4s.pass (-1) := by
  exact ⟨
  a.segment step0 0 (by decide) (by unfold Step.Valid; decide +kernel) w0,
  a.segment step1 1 (by decide) (by unfold Step.Valid; decide +kernel) w1,
  a.segment step2 2 (by decide) (by unfold Step.Valid; decide +kernel) w2,
  a.segment step3 3 (by decide) (by unfold Step.Valid; decide +kernel) w3,
  a.segment step4 4 (by decide) (by unfold Step.Valid; decide +kernel) w4,
  a.segment step5 5 (by decide) (by unfold Step.Valid; decide +kernel) w5,
  a.segment step6 6 (by decide) (by unfold Step.Valid; decide +kernel) w6,
  a.segment step7 7 (by decide) (by unfold Step.Valid; decide +kernel) w7,
  a.segment step8 8 (by decide) (by unfold Step.Valid; decide +kernel) w8,
  a.segment step9 9 (by decide) (by unfold Step.Valid; decide +kernel) w9,
  a.segment step10 10 (by decide) (by unfold Step.Valid; decide +kernel) w10,
  a.segment step11 11 (by decide) (by unfold Step.Valid; decide +kernel) w11,
  a.segment step12 12 (by decide) (by unfold Step.Valid; decide +kernel) w12,
  a.segment step13 13 (by decide) (by unfold Step.Valid; decide +kernel) w13,
  a.segment step14 14 (by decide) (by unfold Step.Valid; decide +kernel) w14,
  a.segment step15 15 (by decide) (by unfold Step.Valid; decide +kernel) w15,
  a.segment step16 16 (by decide) (by unfold Step.Valid; decide +kernel) w16,
  a.segment step17 17 (by decide) (by unfold Step.Valid; decide +kernel) w17,
  a.segment step18 18 (by decide) (by unfold Step.Valid; decide +kernel) w18,
  a.segment step19 19 (by decide) (by unfold Step.Valid; decide +kernel) w19,
  a.segment step20 20 (by decide) (by unfold Step.Valid; decide +kernel) w20,
  a.segment step21 21 (by decide) (by unfold Step.Valid; decide +kernel) w21,
  a.segment step22 22 (by decide) (by unfold Step.Valid; decide +kernel) w22,
  a.segment step23 23 (by decide) (by unfold Step.Valid; decide +kernel) w23,
  a.segment step24 24 (by decide) (by unfold Step.Valid; decide +kernel) w24,
  a.segment step25 25 (by decide) (by unfold Step.Valid; decide +kernel) w25,
  a.segment step26 26 (by decide) (by unfold Step.Valid; decide +kernel) w26,
  a.segment step27 27 (by decide) (by unfold Step.Valid; decide +kernel) w27,
  a.segment step28 28 (by decide) (by unfold Step.Valid; decide +kernel) w28,
  a.segment step29 29 (by decide) (by unfold Step.Valid; decide +kernel) w29,
  a.segment step30 30 (by decide) (by unfold Step.Valid; decide +kernel) w30,
  a.segment step31 31 (by decide) (by unfold Step.Valid; decide +kernel) w31,
  a.segment step32 32 (by decide) (by unfold Step.Valid; decide +kernel) w32,
  a.segment step33 33 (by decide) (by unfold Step.Valid; decide +kernel) w33,
  a.segment step34 34 (by decide) (by unfold Step.Valid; decide +kernel) w34,
  a.segment step35 35 (by decide) (by unfold Step.Valid; decide +kernel) w35,
  a.segment step36 36 (by decide) (by unfold Step.Valid; decide +kernel) w36,
  a.segment step37 37 (by decide) (by unfold Step.Valid; decide +kernel) w37,
  a.segment step38 38 (by decide) (by unfold Step.Valid; decide +kernel) w38,
  a.segment step39 39 (by decide) (by unfold Step.Valid; decide +kernel) w39,
  a.segment step40 40 (by decide) (by unfold Step.Valid; decide +kernel) w40⟩

theorem Approved.high (a : Approved) : u4s.pass 1 := by
  exact ⟨
  a.segment step41 41 (by decide) (by unfold Step.Valid; decide +kernel) w41,
  a.segment step42 42 (by decide) (by unfold Step.Valid; decide +kernel) w42,
  a.segment step43 43 (by decide) (by unfold Step.Valid; decide +kernel) w43,
  a.segment step44 44 (by decide) (by unfold Step.Valid; decide +kernel) w44,
  a.segment step45 45 (by decide) (by unfold Step.Valid; decide +kernel) w45,
  a.segment step46 46 (by decide) (by unfold Step.Valid; decide +kernel) w46,
  a.segment step47 47 (by decide) (by unfold Step.Valid; decide +kernel) w47,
  a.segment step48 48 (by decide) (by unfold Step.Valid; decide +kernel) w48,
  a.segment step49 49 (by decide) (by unfold Step.Valid; decide +kernel) w49,
  a.segment step50 50 (by decide) (by unfold Step.Valid; decide +kernel) w50,
  a.segment step51 51 (by decide) (by unfold Step.Valid; decide +kernel) w51,
  a.segment step52 52 (by decide) (by unfold Step.Valid; decide +kernel) w52,
  a.segment step53 53 (by decide) (by unfold Step.Valid; decide +kernel) w53,
  a.segment step54 54 (by decide) (by unfold Step.Valid; decide +kernel) w54,
  a.segment step55 55 (by decide) (by unfold Step.Valid; decide +kernel) w55,
  a.segment step56 56 (by decide) (by unfold Step.Valid; decide +kernel) w56,
  a.segment step57 57 (by decide) (by unfold Step.Valid; decide +kernel) w57⟩

end
end V4.Data
#print axioms V4.Data.Approved.low
#print axioms V4.Data.Approved.high
