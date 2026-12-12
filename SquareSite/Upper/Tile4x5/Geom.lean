import SquareSite.Upper.Tile4x5Master
import SquareSite.Upper.Tile4x5.OrbCode
import SquareSite.Upper.Tile4x5.TreeA
import SquareSite.Upper.Tile4x5.TreeB
import SquareSite.Upper.Tile4x5.Benes
import SquareSite.Upper.Tile4x5.AllRuns
import SquareSite.Upper.Tile4x5.GeomGroup0
import SquareSite.Upper.Tile4x5.GeomGroup1
import SquareSite.Upper.Tile4x5.GeomGroup2
import SquareSite.Upper.Tile4x5.GeomGroup3

namespace SquareSite.Upper.Tile4x5
open SquareSite SquareSite.Upper.TileCertEngine SquareSite.Upper.Tile4x5Benes SquareSite.Upper.Tile4x5Master

def geomCert : GeomCert4x5 where
  orbCodeTree := orbCodeTree
  hcode0 := orbCodeTree_zero
  tA := tA
  cntTree := cntTree
  htA_wf := tA_wellFormed
  hcnt_wf := cntTree_wellFormed
  htA_chk := tA_check
  tB := tB
  htB_wf := tB_wellFormed
  hbenes := sumBTree_tA_eq_tB
  nActive := 693
  hnActive := by omega
  leafRuns := leafRunsFast
  hactive := fun idx hidx =>
    if h0 : idx < 173 then geomGroup0_active idx (Nat.zero_le _) h0
    else if h1 : idx < 346 then geomGroup1_active idx (by omega) h1
    else if h2 : idx < 519 then geomGroup2_active idx (by omega) h2
    else geomGroup3_active idx (by omega) hidx
  hpad := tB_pad

end SquareSite.Upper.Tile4x5
