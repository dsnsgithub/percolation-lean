import SquareSite.V4.Layout
import SquareSite.V4.Data.LayerOk0
import SquareSite.V4.Data.LayerOk1
import SquareSite.V4.Data.LayerOk2
import SquareSite.V4.Data.LayerOk3
import SquareSite.V4.Data.LayerOk4
import SquareSite.V4.Data.LayerOk5
import SquareSite.V4.Data.LayerOk6
import SquareSite.V4.Data.LayerOk7
import SquareSite.V4.Data.LayerOk8
import SquareSite.V4.Data.LayerOk9
import SquareSite.V4.Data.LayerOk10
import SquareSite.V4.Data.LayerOk11
import SquareSite.V4.Data.LayerOk12
import SquareSite.V4.Data.LayerOk13
import SquareSite.V4.Data.Listed
import SquareSite.V4.Data.Flip0
import SquareSite.V4.Data.Flip1
import SquareSite.V4.Data.Attached
namespace V4.Data
open Net
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
lemma del0 : Delete 15728064 15727040 10 := deleteCheck (by decide +kernel)
lemma del1 : Delete 15727040 15726976 6 := deleteCheck (by decide +kernel)
lemma del2 : Delete 15726976 15694208 15 := deleteCheck (by decide +kernel)
lemma del3 : Delete 15694208 13597056 21 := deleteCheck (by decide +kernel)
lemma del4 : Delete 13597056 13580672 14 := deleteCheck (by decide +kernel)
lemma del5 : Delete 13580672 13056384 19 := deleteCheck (by decide +kernel)
lemma del6 : Delete 13056384 13056128 8 := deleteCheck (by decide +kernel)
lemma del7 : Delete 13056128 13056000 7 := deleteCheck (by decide +kernel)
lemma del8 : Delete 13056000 4667392 23 := deleteCheck (by decide +kernel)
lemma del9 : Delete 4667392 473088 22 := deleteCheck (by decide +kernel)
lemma del10 : Delete 473088 210944 18 := deleteCheck (by decide +kernel)
lemma del11 : Delete 210944 202752 13 := deleteCheck (by decide +kernel)
lemma del12 : Delete 202752 200704 11 := deleteCheck (by decide +kernel)
lemma del13 : Delete 200704 135168 16 := deleteCheck (by decide +kernel)
theorem history : Verified dy0 Net.H Net.order :=
  .next del0 dok0 (
  .next del1 dok1 (
  .next del2 dok2 (
  .next del3 dok3 (
  .next del4 dok4 (
  .next del5 dok5 (
  .next del6 dok6 (
  .next del7 dok7 (
  .next del8 dok8 (
  .next del9 dok9 (
  .next del10 dok10 (
  .next del11 dok11 (
  .next del12 dok12 (
  .next del13 dok13 (.base dyLast))))))))))))))
theorem orderedKeys : sorted dy0 = true := increasing
theorem firstZero : firstEmpty dy0.graph = true := leading
theorem orbitX : orbit dy0 flipX true hs0 := inv0
theorem orbitY : orbit dy0 flipY false hs1 := inv1
theorem pairBills : pairClaims dy0 (Packed.atC ct) hc := gotClauses
end V4.Data
#print axioms V4.Data.history
