import SquareSite.V4.Data.Group0
import SquareSite.V4.Data.Group1
import SquareSite.V4.Data.Group2
import SquareSite.V4.Data.Group3
import SquareSite.V4.Data.Group4
import SquareSite.V4.Data.Group5
import SquareSite.V4.Data.Group6
import SquareSite.V4.Data.Group7
import SquareSite.V4.Data.Group8
import SquareSite.V4.Data.Group9
import SquareSite.V4.Data.Group10
import SquareSite.V4.Data.Group11
import SquareSite.V4.Data.Group12
import SquareSite.V4.Data.Prefix2
import SquareSite.V4.Data.Prefix3
import SquareSite.V4.Data.Prefix4
import SquareSite.V4.Data.Prefix5
import SquareSite.V4.Data.Prefix6
import SquareSite.V4.Data.Prefix7
import SquareSite.V4.Data.Prefix8
import SquareSite.V4.Data.Prefix9
import SquareSite.V4.Data.Prefix10
import SquareSite.V4.Data.Prefix11
import SquareSite.V4.Data.Prefix12
import SquareSite.V4.Data.Grid0
import SquareSite.V4.Data.Grid1
import SquareSite.V4.Data.Grid2
import SquareSite.V4.Data.Grid3
import SquareSite.V4.Data.Grid4
import SquareSite.V4.Data.Grid5
import SquareSite.V4.Data.Grid6
import SquareSite.V4.Data.Grid7
import SquareSite.V4.Data.Grid8
import SquareSite.V4.Data.Grid9
import SquareSite.V4.Data.Grid10
import SquareSite.V4.Data.Grid11
import SquareSite.V4.Data.Grid12
import SquareSite.V4.Data.Grid13
import SquareSite.V4.Data.Grid14
import SquareSite.V4.Data.Grid15
import SquareSite.V4.Data.Grid16
import SquareSite.V4.Data.Grid17
import SquareSite.V4.Data.Grid18
import SquareSite.V4.Data.Grid19
import SquareSite.V4.Data.Grid20
import SquareSite.V4.Data.Grid21
import SquareSite.V4.Data.Grid22
import SquareSite.V4.Data.Grid23
import SquareSite.V4.Data.Grid24
import SquareSite.V4.Data.Grid25
import SquareSite.V4.Data.Grid26
import SquareSite.V4.Data.Grid27
import SquareSite.V4.Data.Grid28
import SquareSite.V4.Data.Grid29
import SquareSite.V4.Tiling
namespace V4.Data
open Front
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

theorem rows2 : Exhaustive nc2 2 :=
  all_patterns start2r1 (by decide +kernel) (by decide) included2
theorem rows3 : Exhaustive nc3 3 :=
  all_patterns start3r2 (by decide +kernel) (by decide) included3
theorem rows4 : Exhaustive nc4 4 :=
  all_patterns start4r3 (by decide +kernel) (by decide) included4
theorem rows5 : Exhaustive nc5 5 :=
  all_patterns start5r4 (by decide +kernel) (by decide) included5
theorem rows6 : Exhaustive nc6 6 :=
  all_patterns start6r5 (by decide +kernel) (by decide) included6
theorem rows7 : Exhaustive nc7 7 :=
  all_patterns start7r6 (by decide +kernel) (by decide) included7
theorem rows8 : Exhaustive nc8 8 :=
  all_patterns start8r7 (by decide +kernel) (by decide) included8
theorem rows9 : Exhaustive nc9 9 :=
  all_patterns start9r8 (by decide +kernel) (by decide) included9
theorem rows10 : Exhaustive nc10 10 :=
  all_patterns start10r9 (by decide +kernel) (by decide) included10
theorem rows11 : Exhaustive nc11 11 :=
  all_patterns start11r10 (by decide +kernel) (by decide) included11
theorem rows12 : Exhaustive nc12 12 :=
  all_patterns start12r11 (by decide +kernel) (by decide) included12
theorem zone0 : Segment (Net.atN wf) lay 6 55 2 :=
  tile_accept (P:=gp0) (n:=49) (a:=Net.atN ang0) (p:=rt0) covers0 rows2 (by decide +kernel)
theorem zone1 : Segment (Net.atN wf) lay 55 316 3 :=
  tile_accept (P:=gp1) (n:=261) (a:=Net.atN ang1) (p:=rt1) covers1 rows3 (by decide +kernel)
theorem zone2 : Segment (Net.atN wf) lay 316 1219 4 :=
  tile_accept (P:=gp2) (n:=903) (a:=Net.atN ang2) (p:=rt2) covers2 rows4 (by decide +kernel)
theorem zone3 : Segment (Net.atN wf) lay 1219 3065 5 :=
  tile_accept (P:=gp3) (n:=1846) (a:=Net.atN ang3) (p:=rt3) covers3 rows5 (by decide +kernel)
theorem zone4 : Segment (Net.atN wf) lay 3065 5419 6 :=
  tile_accept (P:=gp4) (n:=2354) (a:=Net.atN ang4) (p:=rt4) covers4 rows6 (by decide +kernel)
theorem zone5 : Segment (Net.atN wf) lay 5419 6053 7 :=
  tile_accept (P:=gp5) (n:=634) (a:=Net.atN ang5) (p:=rt5) covers5 rows7 (by decide +kernel)
theorem zone6 : Segment (Net.atN wf) lay 6053 6687 7 :=
  tile_accept (P:=gp6) (n:=634) (a:=Net.atN ang6) (p:=rt6) covers6 rows7 (by decide +kernel)
theorem zone7 : Segment (Net.atN wf) lay 6687 7265 7 :=
  tile_accept (P:=gp7) (n:=578) (a:=Net.atN ang7) (p:=rt7) covers7 rows7 (by decide +kernel)
theorem zone8 : Segment (Net.atN wf) lay 7265 7423 8 :=
  tile_accept (P:=gp8) (n:=158) (a:=Net.atN ang8) (p:=rt8) covers8 rows8 (by decide +kernel)
theorem zone9 : Segment (Net.atN wf) lay 7423 7581 8 :=
  tile_accept (P:=gp9) (n:=158) (a:=Net.atN ang9) (p:=rt9) covers9 rows8 (by decide +kernel)
theorem zone10 : Segment (Net.atN wf) lay 7581 7739 8 :=
  tile_accept (P:=gp10) (n:=158) (a:=Net.atN ang10) (p:=rt10) covers10 rows8 (by decide +kernel)
theorem zone11 : Segment (Net.atN wf) lay 7739 7897 8 :=
  tile_accept (P:=gp11) (n:=158) (a:=Net.atN ang11) (p:=rt11) covers11 rows8 (by decide +kernel)
theorem zone12 : Segment (Net.atN wf) lay 7897 8055 8 :=
  tile_accept (P:=gp12) (n:=158) (a:=Net.atN ang12) (p:=rt12) covers12 rows8 (by decide +kernel)
theorem zone13 : Segment (Net.atN wf) lay 8055 8168 8 :=
  tile_accept (P:=gp13) (n:=113) (a:=Net.atN ang13) (p:=rt13) covers13 rows8 (by decide +kernel)
theorem zone14 : Segment (Net.atN wf) lay 8168 8207 9 :=
  tile_accept (P:=gp14) (n:=39) (a:=Net.atN ang14) (p:=rt14) covers14 rows9 (by decide +kernel)
theorem zone15 : Segment (Net.atN wf) lay 8207 8246 9 :=
  tile_accept (P:=gp15) (n:=39) (a:=Net.atN ang15) (p:=rt15) covers15 rows9 (by decide +kernel)
theorem zone16 : Segment (Net.atN wf) lay 8246 8285 9 :=
  tile_accept (P:=gp16) (n:=39) (a:=Net.atN ang16) (p:=rt16) covers16 rows9 (by decide +kernel)
theorem zone17 : Segment (Net.atN wf) lay 8285 8324 9 :=
  tile_accept (P:=gp17) (n:=39) (a:=Net.atN ang17) (p:=rt17) covers17 rows9 (by decide +kernel)
theorem zone18 : Segment (Net.atN wf) lay 8324 8363 9 :=
  tile_accept (P:=gp18) (n:=39) (a:=Net.atN ang18) (p:=rt18) covers18 rows9 (by decide +kernel)
theorem zone19 : Segment (Net.atN wf) lay 8363 8402 9 :=
  tile_accept (P:=gp19) (n:=39) (a:=Net.atN ang19) (p:=rt19) covers19 rows9 (by decide +kernel)
theorem zone20 : Segment (Net.atN wf) lay 8402 8429 9 :=
  tile_accept (P:=gp20) (n:=27) (a:=Net.atN ang20) (p:=rt20) covers20 rows9 (by decide +kernel)
theorem zone21 : Segment (Net.atN wf) lay 8429 8439 10 :=
  tile_accept (P:=gp21) (n:=10) (a:=Net.atN ang21) (p:=rt21) covers21 rows10 (by decide +kernel)
theorem zone22 : Segment (Net.atN wf) lay 8439 8449 10 :=
  tile_accept (P:=gp22) (n:=10) (a:=Net.atN ang22) (p:=rt22) covers22 rows10 (by decide +kernel)
theorem zone23 : Segment (Net.atN wf) lay 8449 8459 10 :=
  tile_accept (P:=gp23) (n:=10) (a:=Net.atN ang23) (p:=rt23) covers23 rows10 (by decide +kernel)
theorem zone24 : Segment (Net.atN wf) lay 8459 8469 10 :=
  tile_accept (P:=gp24) (n:=10) (a:=Net.atN ang24) (p:=rt24) covers24 rows10 (by decide +kernel)
theorem zone25 : Segment (Net.atN wf) lay 8469 8478 10 :=
  tile_accept (P:=gp25) (n:=9) (a:=Net.atN ang25) (p:=rt25) covers25 rows10 (by decide +kernel)
theorem zone26 : Segment (Net.atN wf) lay 8478 8480 11 :=
  tile_accept (P:=gp26) (n:=2) (a:=Net.atN ang26) (p:=rt26) covers26 rows11 (by decide +kernel)
theorem zone27 : Segment (Net.atN wf) lay 8480 8482 11 :=
  tile_accept (P:=gp27) (n:=2) (a:=Net.atN ang27) (p:=rt27) covers27 rows11 (by decide +kernel)
theorem zone28 : Segment (Net.atN wf) lay 8482 8483 11 :=
  tile_accept (P:=gp28) (n:=1) (a:=Net.atN ang28) (p:=rt28) covers28 rows11 (by decide +kernel)
theorem zone29 : Segment (Net.atN wf) lay 8483 8484 12 :=
  tile_accept (P:=gp29) (n:=1) (a:=Net.atN ang29) (p:=rt29) covers29 rows12 (by decide +kernel)
theorem region0 : Scope (Net.atN wf) lay 0 1 :=
  region local0 (by decide) (Front.short _ _ _ _ (by decide))
theorem region1 : Scope (Net.atN wf) lay 1 6 :=
  region local1 (by decide) (Front.short _ _ _ _ (by decide))
theorem region2 : Scope (Net.atN wf) lay 6 55 :=
  region local2 (by decide) zone0
theorem region3 : Scope (Net.atN wf) lay 55 316 :=
  region local3 (by decide) zone1
theorem region4 : Scope (Net.atN wf) lay 316 1219 :=
  region local4 (by decide) zone2
theorem region5 : Scope (Net.atN wf) lay 1219 3065 :=
  region local5 (by decide) zone3
theorem region6 : Scope (Net.atN wf) lay 3065 5419 :=
  region local6 (by decide) zone4
theorem region7 : Scope (Net.atN wf) lay 5419 7265 :=
  region local7 (by decide) (Segment.add zone5 (Segment.add zone6 zone7))
theorem region8 : Scope (Net.atN wf) lay 7265 8168 :=
  region local8 (by decide) (Segment.add (Segment.add zone8 (Segment.add zone9 zone10)) (Segment.add zone11 (Segment.add zone12 zone13)))
theorem region9 : Scope (Net.atN wf) lay 8168 8429 :=
  region local9 (by decide) (Segment.add (Segment.add zone14 (Segment.add zone15 zone16)) (Segment.add (Segment.add zone17 zone18) (Segment.add zone19 zone20)))
theorem region10 : Scope (Net.atN wf) lay 8429 8478 :=
  region local10 (by decide) (Segment.add (Segment.add zone21 zone22) (Segment.add zone23 (Segment.add zone24 zone25)))
theorem region11 : Scope (Net.atN wf) lay 8478 8483 :=
  region local11 (by decide) (Segment.add zone26 (Segment.add zone27 zone28))
theorem region12 : Scope (Net.atN wf) lay 8483 8484 :=
  region local12 (by decide) zone29
theorem tiled : Tiled (Net.atN wf) := ⟨lay,directions,axes,casesOf,
  (Scope.add (Scope.add (Scope.add region0 (Scope.add region1 region2)) (Scope.add region3 (Scope.add region4 region5))) (Scope.add (Scope.add region6 (Scope.add region7 region8)) (Scope.add (Scope.add region9 region10) (Scope.add region11 region12))))⟩
end V4.Data
#print axioms V4.Data.tiled
