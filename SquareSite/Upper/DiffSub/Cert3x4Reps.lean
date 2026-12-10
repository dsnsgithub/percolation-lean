module

public import SquareSite.Upper.DiffSub.Cert3x4Data

@[expose] public section

namespace SquareSite.Upper.DiffSub.Cert3x4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem hrepSigs34 : checkRepSigs reps34 repSigs34 = true := rfl

end SquareSite.Upper.DiffSub.Cert3x4
