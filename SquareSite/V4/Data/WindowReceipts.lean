import SquareSite.V4.Rolls
import SquareSite.V4.Data.Receipts0
import SquareSite.V4.Data.Receipts1
import SquareSite.V4.Data.Receipts2
import SquareSite.V4.Data.Receipts3
import SquareSite.V4.Data.Receipts4
import SquareSite.V4.Data.Receipts5
import SquareSite.V4.Data.Receipts6
import SquareSite.V4.Data.Receipts7
import SquareSite.V4.Data.Receipts8
import SquareSite.V4.Data.Receipts9
import SquareSite.V4.Data.Receipts10
import SquareSite.V4.Data.Receipts11
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
open Packed Net Route
theorem payments : Prices book allP addresses := by
  have a : Span (PaidAt book allP addresses) 0 2934 := (Span.join (Span.join (Span.join (Span.join (Span.join (Span.join covered0 covered1) (Span.join covered2 (Span.join covered3 covered4))) (Span.join (Span.join covered5 (Span.join covered6 covered7)) (Span.join covered8 (Span.join covered9 covered10)))) (Span.join (Span.join (Span.join covered11 (Span.join covered12 covered13)) (Span.join covered14 (Span.join covered15 covered16))) (Span.join (Span.join covered17 (Span.join covered18 covered19)) (Span.join covered20 (Span.join covered21 covered22))))) (Span.join (Span.join (Span.join (Span.join covered23 covered24) (Span.join covered25 (Span.join covered26 covered27))) (Span.join (Span.join covered28 (Span.join covered29 covered30)) (Span.join covered31 (Span.join covered32 covered33)))) (Span.join (Span.join (Span.join covered34 (Span.join covered35 covered36)) (Span.join covered37 (Span.join covered38 covered39))) (Span.join (Span.join covered40 (Span.join covered41 covered42)) (Span.join covered43 (Span.join covered44 covered45)))))) (Span.join (Span.join (Span.join (Span.join (Span.join covered46 covered47) (Span.join covered48 (Span.join covered49 covered50))) (Span.join (Span.join covered51 (Span.join covered52 covered53)) (Span.join covered54 (Span.join covered55 covered56)))) (Span.join (Span.join (Span.join covered57 (Span.join covered58 covered59)) (Span.join covered60 (Span.join covered61 covered62))) (Span.join (Span.join covered63 (Span.join covered64 covered65)) (Span.join covered66 (Span.join covered67 covered68))))) (Span.join (Span.join (Span.join (Span.join covered69 covered70) (Span.join covered71 (Span.join covered72 covered73))) (Span.join (Span.join covered74 (Span.join covered75 covered76)) (Span.join covered77 (Span.join covered78 covered79)))) (Span.join (Span.join (Span.join covered80 (Span.join covered81 covered82)) (Span.join covered83 (Span.join covered84 covered85))) (Span.join (Span.join covered86 (Span.join covered87 covered88)) (Span.join covered89 (Span.join covered90 covered91)))))))
  exact a.all
#print axioms payments
end V4.Data
