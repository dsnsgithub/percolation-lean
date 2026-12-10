module

public import SquareSite.Upper.DiffSub.Cert3x4Data

@[expose] public section

namespace SquareSite.Upper.DiffSub.Cert3x4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem hrepSymSigs34_3 :
    ((reps34.zip repSymSigs34).extract 747 993).all (fun ((ma, mb), (s0, s1, s2, s3)) ↦
      (bdrySig34 (symA34 0 ma) (symB34 0 mb) == s0) &&
      (bdrySig34 (symA34 1 ma) (symB34 1 mb) == s1) &&
      (bdrySig34 (symA34 2 ma) (symB34 2 mb) == s2) &&
      (bdrySig34 (symA34 3 ma) (symB34 3 mb) == s3)) = true := rfl

end SquareSite.Upper.DiffSub.Cert3x4
